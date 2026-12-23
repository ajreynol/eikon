// The cvc5 side of scripts/compare-nodes --equality-engine: equality engines
// (src/theory/uf/equality_engine*), their EqProof explanations, and the
// proof-producing ProofEqEngine. examples/compare_nodes/equality.rs is the
// eikon side, and equality_engine_script in scripts/compare-nodes writes the
// commands, which are documented there. Every answer is printed text after
// "p= ": the engines make nodes of their own (evaluations, explanations,
// proofs), so ids after the first such command would not be comparable.
//
// Conjunctions that close a SCOPE come from an unordered set in cvc5's
// ProofNodeManager::mkScope, so they are printed with their conjuncts sorted
// by text, as are SCOPE's arguments.

#include <deque>

#include "proof/proof_node_algorithm.h"
#include "proof/theory_proof_step_buffer.h"
#include "smt/assertions.h"
#include "smt/illegal_checker.h"
#include "smt/logic_exception.h"
#include "smt/solver_engine.h"
#include "theory/trust_substitutions.h"
#include "theory/arith/arith_rewriter.h"
#include "theory/builtin/proof_checker.h"
#include "theory/quantifiers/proof_checker.h"
#include "theory/uf/eq_proof.h"
#include "theory/uf/equality_engine.h"
#include "theory/uf/equality_engine_iterator.h"
#include "theory/uf/proof_equality_engine.h"

namespace equality_cases {

using theory::TheoryId;
using theory::eq::EqProof;
using theory::eq::EqualityEngine;
using theory::eq::ProofEqEngine;

static const char* theoryName(TheoryId t)
{
  switch (t)
  {
    case theory::THEORY_UF: return "THEORY_UF";
    case theory::THEORY_ARITH: return "THEORY_ARITH";
    case theory::THEORY_ARRAYS: return "THEORY_ARRAYS";
    default: return "THEORY_OTHER";
  }
}

static TheoryId theoryOf(const std::string& s)
{
  if (s == "THEORY_UF") return theory::THEORY_UF;
  if (s == "THEORY_ARITH") return theory::THEORY_ARITH;
  return theory::THEORY_ARRAYS;
}

static std::string text(const Node& n)
{
  return n.isNull() ? std::string("null") : n.toString();
}

// A conjunction with its conjuncts sorted by text.
static Node sortedAnd(const Node& n)
{
  if (n.getKind() != Kind::AND) return n;
  std::vector<Node> cs(n.begin(), n.end());
  std::stable_sort(cs.begin(), cs.end(), [](const Node& a, const Node& b) {
    return a.toString() < b.toString();
  });
  return n.getNodeManager()->mkNode(Kind::AND, cs);
}

// n, with a conjunction at its top or under its top IMPLIES or NOT sorted.
static std::string norm(const Node& n)
{
  if (n.isNull()) return "null";
  NodeManager* nm = n.getNodeManager();
  if (n.getKind() == Kind::AND) return sortedAnd(n).toString();
  if (n.getKind() == Kind::IMPLIES && n[0].getKind() == Kind::AND)
    return nm->mkNode(Kind::IMPLIES, sortedAnd(n[0]), n[1]).toString();
  if (n.getKind() == Kind::NOT && n[0].getKind() == Kind::AND)
    return sortedAnd(n[0]).notNode().toString();
  return n.toString();
}

static std::string list(const std::vector<TNode>& v)
{
  std::string s = "[";
  for (size_t i = 0; i < v.size(); ++i) s += (i ? ", " : "") + text(v[i]);
  return s + "]";
}

// What a proof proves: its conclusion and its free assumptions, sorted. The
// steps are not compared, as eikon's proofs need only check (docs/porting.md,
// "What must match").
static std::string proofText(const std::shared_ptr<ProofNode>& p)
{
  if (p == nullptr) return "none";
  std::vector<Node> assumps;
  expr::getFreeAssumptions(p.get(), assumps);
  std::vector<std::string> texts;
  for (const Node& a : assumps) texts.push_back(norm(a));
  std::sort(texts.begin(), texts.end());
  texts.erase(std::unique(texts.begin(), texts.end()), texts.end());
  std::string out = norm(p->getResult()) + " from [";
  for (size_t i = 0; i < texts.size(); ++i) out += (i ? ", " : "") + texts[i];
  return out + "]";
}

static void showEqProof(const EqProof& p, size_t& budget, std::string& out)
{
  if (budget == 0)
  {
    out += "...";
    return;
  }
  --budget;
  out += "(" + std::to_string(static_cast<unsigned>(p.d_id)) + " " + text(p.d_node);
  for (const std::shared_ptr<EqProof>& c : p.d_children)
  {
    out += " ";
    showEqProof(*c, budget, out);
  }
  out += ")";
}

static const char* kindName(TrustNodeKind k)
{
  switch (k)
  {
    case TrustNodeKind::CONFLICT: return "CONFLICT";
    case TrustNodeKind::LEMMA: return "LEMMA";
    case TrustNodeKind::PROP_EXP: return "PROP_EXP";
    case TrustNodeKind::REWRITE: return "REWRITE";
    default: return "INVALID";
  }
}

// Logs every callback, rejects one trigger callback on request, and explains
// a constant conflict from inside the callback, as the central equality
// engine manager does.
class Notify : public theory::eq::EqualityEngineNotify
{
 public:
  Notify(std::vector<std::string>& log, int& reject, const std::string& name)
      : d_log(log), d_reject(reject), d_name(name)
  {
  }
  bool eqNotifyTriggerPredicate(TNode predicate, bool value) override
  {
    d_log.push_back(d_name + " pred " + text(predicate) + " " + (value ? "1" : "0"));
    return accept();
  }
  bool eqNotifyTriggerTermEquality(TheoryId tag, TNode t1, TNode t2, bool value) override
  {
    d_log.push_back(d_name + " term " + theoryName(tag) + " " + text(t1) + " "
                    + text(t2) + " " + (value ? "1" : "0"));
    return accept();
  }
  void eqNotifyConstantTermMerge(TNode t1, TNode t2) override
  {
    d_conflict = {t1, t2};
    if (d_master)
    {
      // A master engine's edges from its slaves have no reasons, and nothing
      // asks it for explanations (EqEngineManagerDistributed's master notify).
      d_log.push_back(d_name + " constants " + text(t1) + " " + text(t2));
      return;
    }
    std::vector<TNode> assumptions;
    d_ee->explainEquality(t1, t2, true, assumptions);
    d_log.push_back(d_name + " constants " + text(t1) + " " + text(t2) + " "
                    + list(assumptions));
  }
  void eqNotifyNewClass(TNode t) override
  {
    d_log.push_back(d_name + " class " + text(t));
  }
  void eqNotifyMerge(TNode t1, TNode t2) override
  {
    d_log.push_back(d_name + " merge " + text(t1) + " " + text(t2));
  }
  void eqNotifyDisequal(TNode t1, TNode t2, TNode reason) override
  {
    d_log.push_back(d_name + " diseq " + text(t1) + " " + text(t2) + " " + text(reason));
  }
  EqualityEngine* d_ee = nullptr;
  std::vector<Node> d_conflict;
  // whether this engine is another's master
  bool d_master = false;

 private:
  bool accept() { return d_reject < 0 || --d_reject != 0; }
  std::vector<std::string>& d_log;
  int& d_reject;
  std::string d_name;
};

struct Engine
{
  std::unique_ptr<Notify> notify;
  std::unique_ptr<EqualityEngine> ee;
  std::unique_ptr<ProofEqEngine> pfee;
  // The SAT level at which ProofEqEngine produced a conflict, or -1. A
  // conflict's explanation stays in the engine's lazy proof until the SAT
  // context is popped below that level.
  int conflictLevel = -1;
};

// A theory in conflict, by its engine or by a conflict it sent, asserts and
// explains nothing until the SAT solver backtracks (Theory::check,
// InferenceManagerBuffered::doPendingFacts, TheoryState::isInConflict).
static bool inConflict(const Engine& g)
{
  return !g.ee->consistent() || g.conflictLevel >= 0;
}

class Cases
{
 public:
  Cases(NodeManager& nm) : d_nm(nm) {}

  void op(std::istringstream& in, const std::vector<Node>& live)
  {
    std::string op;
    in >> op;
    d_log.clear();
    std::string answer = run(op, in, live);
    std::cout << "p= " << answer;
    for (const std::string& l : d_log) std::cout << " | " << l;
    std::cout << "\n";
  }

 private:
  std::string run(const std::string& op, std::istringstream& in, const std::vector<Node>& live)
  {
    if (op == "init")
    {
      d_opts.write_proof().proofCheck = options::ProofCheckMode::EAGER;
      d_env.reset(new Env(&d_nm, &d_opts));
      (d_env.get()->*envFinishInit(EnvFinishInit()))(nullptr);
      theory::Rewriter* rr = d_env->getRewriter();
      d_builtin.reset(new theory::builtin::TheoryBuiltinRewriter(&d_nm));
      d_boolean.reset(new theory::booleans::TheoryBoolRewriter(&d_nm));
      d_uf.reset(new theory::uf::TheoryUfRewriter(&d_nm));
      d_opElim.reset(new theory::arith::OperatorElim(*d_env));
      d_arith.reset(new theory::arith::ArithRewriter(&d_nm, *d_opElim, false));
      for (uint32_t i = 0; i < theory::THEORY_LAST; i++)
        rr->registerTheoryRewriter(static_cast<TheoryId>(i), d_builtin.get());
      rr->registerTheoryRewriter(theory::THEORY_BOOL, d_boolean.get());
      rr->registerTheoryRewriter(theory::THEORY_UF, d_uf.get());
      rr->registerTheoryRewriter(theory::THEORY_ARITH, d_arith.get());
      d_stats.reset(new StatisticsRegistry(false));
      d_checker.reset(new ProofChecker(*d_stats, options::ProofCheckMode::EAGER));
      d_pnm.reset(new ProofNodeManager(&d_nm, d_opts, rr, d_checker.get()));
      d_env.get()->*envProofManager(EnvProofManager()) = d_pnm.get();
      d_builtinChecker.reset(new theory::builtin::BuiltinProofRuleChecker(&d_nm, rr, *d_env));
      d_boolChecker.reset(new theory::booleans::BoolProofRuleChecker(&d_nm));
      d_ufChecker.reset(new theory::uf::UfProofRuleChecker(&d_nm));
      d_quantChecker.reset(new theory::quantifiers::QuantifiersProofRuleChecker(&d_nm));
      d_builtinChecker->registerTo(d_checker.get());
      d_boolChecker->registerTo(d_checker.get());
      d_ufChecker->registerTo(d_checker.get());
      d_quantChecker->registerTo(d_checker.get());
      // eikon's INSTANTIATE checker asks for the checked type of its
      // quantifier ("Quantifier proof steps can capture variables" in
      // cvc5-changes.md), which makes the type of bound variable lists, and
      // cvc5's never does. Made here on both sides, so that the ids of later
      // nodes, which unnamed bound variables print, agree.
      d_boundVarListType = d_nm.boundVarListType();
      return "-";
    }
    if (op == "illegal")
    {
      Options opts;
      opts.write_base().incrementalSolving = true;
      SolverEngine solver(&d_nm, &opts);
      solver.setLogic(std::string("QF_AUFLIA"));
      solver.finishInit();
      Env& env = solver.getEnv();
      smt::Assertions assertions(env);
      size_t n, def;
      in >> n;
      if (in >> def)
      {
        assertions.addDefineFunDefinition(live[def], false);
      }
      assertions.assertFormula(live[n]);
      smt::IllegalChecker checker(env);
      auto check = [&]() -> std::string {
        try
        {
          checker.checkAssertions(assertions);
          return "accepted";
        }
        catch (const LogicException&)
        {
          return "rejected";
        }
      };
      std::string first = check();
      return first + " / " + check();
    }
    cvc5::context::Context* sat = d_env->getContext();
    cvc5::context::UserContext* user = d_env->getUserContext();
    if (op == "tpsb")
    {
      // a TheoryProofStepBuffer on the checker: made anew, then a builtin
      // rule utility or a clause normalization, answered with its result
      // and the buffer's steps
      std::string action;
      in >> action;
      if (action == "new")
      {
        int unique, sym;
        in >> unique >> sym;
        d_tpsb.reset(new TheoryProofStepBuffer(d_checker.get(), unique != 0, sym != 0));
        return "-";
      }
      auto node = [&]() {
        size_t i;
        in >> i;
        return live[i];
      };
      auto nodes = [&]() {
        size_t n;
        in >> n;
        std::vector<Node> v;
        for (size_t j = 0; j < n; j++) v.push_back(node());
        return v;
      };
      auto method = [&]() {
        uint32_t k;
        in >> k;
        return static_cast<MethodId>(k);
      };
      std::string res;
      if (action == "eqintro" || action == "transform")
      {
        Node src = node();
        Node tgt = node();
        std::vector<Node> exp = nodes();
        MethodId ids = method();
        MethodId ida = method();
        MethodId idr = method();
        int useExpected;
        in >> useExpected;
        bool ok = action == "eqintro"
                      ? d_tpsb->applyEqIntro(src, tgt, exp, ids, ida, idr, useExpected != 0)
                      : d_tpsb->applyPredTransform(src, tgt, exp, ids, ida, idr, useExpected != 0);
        res = ok ? "t" : "f";
      }
      else if (action == "intro")
      {
        Node tgt = node();
        std::vector<Node> exp = nodes();
        MethodId ids = method();
        MethodId ida = method();
        MethodId idr = method();
        int useExpected;
        in >> useExpected;
        res = d_tpsb->applyPredIntro(tgt, exp, ids, ida, idr, useExpected != 0) ? "t" : "f";
      }
      else if (action == "elim")
      {
        Node src = node();
        std::vector<Node> exp = nodes();
        MethodId ids = method();
        MethodId ida = method();
        MethodId idr = method();
        res = text(d_tpsb->applyPredElim(src, exp, ids, ida, idr));
      }
      else if (action == "factor") res = text(d_tpsb->factorReorderElimDoubleNeg(node()));
      else if (action == "negelim") res = text(d_tpsb->elimDoubleNegLit(node()));
      else if (action == "clear")
      {
        d_tpsb->clear();
        res = "-";
      }
      else throw std::runtime_error("unknown proof step buffer command");
      std::ostringstream ss;
      ss << res << " steps:" << d_tpsb->getNumSteps();
      for (const auto& [fact, step] : d_tpsb->getSteps())
      {
        ss << " / " << text(fact) << " <- " << step.d_rule;
        for (const Node& c : step.d_children) ss << " " << text(c);
        ss << " ;";
        for (const Node& a : step.d_args) ss << " " << text(a);
      }
      return ss.str();
    }
    if (op == "tsm")
    {
      // a TrustSubstitutionMap on the user context: made, given
      // substitutions (with no generator, a proof step or a generator, or
      // solved from a literal), definitions and the substitutions of
      // another, then applied with and without proofs
      std::string action;
      in >> action;
      if (action == "new")
      {
        std::string ids;
        in >> ids;
        d_tsms.emplace_back(new theory::TrustSubstitutionMap(
            *d_env,
            user,
            "TrustSubstitutionMap",
            TrustId::UNKNOWN_PREPROCESS_LEMMA,
            ids == "literal" ? MethodId::SB_LITERAL : MethodId::SB_DEFAULT));
        return "-";
      }
      size_t k;
      in >> k;
      theory::TrustSubstitutionMap& tsm = *d_tsms[k];
      auto node = [&]() {
        size_t i;
        in >> i;
        return live[i];
      };
      // a generator proving fact by assumption
      auto assumed = [&](const Node& fact) {
        CDProof* pg = new CDProof(*d_env, nullptr, "tsm");
        d_generators.emplace_back(pg);
        pg->addStep(fact, cvc5::ProofRule::ASSUME, {}, {fact});
        return pg;
      };
      if (action == "add")
      {
        Node x = node();
        Node t = node();
        std::string how;
        in >> how;
        if (how == "null") tsm.addSubstitution(x, t);
        else if (how == "rule")
          tsm.addSubstitution(x, t, cvc5::ProofRule::ASSUME, {}, {x.eqNode(t)});
        else tsm.addSubstitution(x, t, assumed(x.eqNode(t)));
        return std::to_string(tsm.get().size());
      }
      if (action == "solved")
      {
        Node x = node();
        Node t = node();
        Node lit = node();
        int gen;
        in >> gen;
        TrustNode tn = TrustNode::mkTrustLemma(lit, gen ? assumed(lit) : nullptr);
        ProofGenerator* pg = tsm.addSubstitutionSolved(x, t, tn);
        std::string size = std::to_string(tsm.get().size());
        return size + " "
               + (pg == nullptr ? std::string("none")
                                : proofText(pg->getProofFor(x.eqNode(t))));
      }
      if (action == "merge")
      {
        size_t src;
        in >> src;
        tsm.addSubstitutions(*d_tsms[src]);
        return std::to_string(tsm.get().size());
      }
      if (action == "def")
      {
        Node f = node();
        Node q = node();
        tsm.addDefinition(f, q, assumed(q));
        return "-";
      }
      if (action == "apply")
      {
        Node n = node();
        int rw;
        in >> rw;
        theory::Rewriter* r = rw ? d_env->getRewriter() : nullptr;
        TrustNode tn = tsm.applyTrusted(n, r);
        std::string plain = text(tsm.apply(n, r));
        return plain + " / " + trustText(tn);
      }
      if (action == "expand")
      {
        auto [nexp, pf] = tsm.expandDefinitions(node(), true);
        return text(nexp) + " / " + proofText(pf);
      }
      if (action == "subs")
      {
        std::vector<std::string> pairs;
        for (const auto& [x, t] : tsm.get().getSubstitutions())
          pairs.push_back(text(x) + "->" + text(t));
        std::sort(pairs.begin(), pairs.end());
        std::string out = std::to_string(pairs.size());
        for (const std::string& pr : pairs) out += " " + pr;
        return out;
      }
      throw std::runtime_error("unknown trust substitution map command");
    }
    if (op == "check")
    {
      // A step checked by the registered proof rule checkers.
      std::string rule;
      size_t nc, na, i;
      in >> rule >> nc;
      std::vector<Node> c, a;
      for (size_t j = 0; j < nc; j++)
      {
        in >> i;
        c.push_back(live[i]);
      }
      in >> na;
      for (size_t j = 0; j < na; j++)
      {
        in >> i;
        a.push_back(live[i]);
      }
      return text(d_checker->checkDebug(proofRuleOf(rule), c, a));
    }
    if (op == "push" || op == "pop" || op == "upush" || op == "upop"
        || op == "backtrack")
    {
      // a user frame's own SAT pops do not go below its first SAT level
      size_t base = d_satLevels.empty() ? 0 : d_satLevels.back() + 1;
      if (op == "push") sat->push();
      else if (op == "pop")
      {
        if (sat->getLevel() > base) sat->pop();
      }
      else if (op == "backtrack")
      {
        // the SAT solver backtracks from engine e's conflict
        size_t e;
        in >> e;
        while (inConflict(d_engines[e]) && sat->getLevel() > base)
        {
          sat->pop();
          popped();
        }
      }
      else if (op == "upush")
      {
        d_satLevels.push_back(sat->getLevel());
        user->push();
        sat->push();
      }
      else
      {
        while (sat->getLevel() > d_satLevels.back()) sat->pop();
        d_satLevels.pop_back();
        user->pop();
      }
      popped();
      return std::to_string(sat->getLevel()) + " " + std::to_string(user->getLevel());
    }
    if (op == "reject")
    {
      in >> d_reject;
      return "-";
    }
    if (op == "trust")
    {
      size_t k;
      in >> k;
      return k < d_trusts.size() ? trustText(d_trusts[k]) : "-";
    }
    size_t e;
    in >> e;
    if (op == "new")
    {
      std::string master;
      int ct, at, interp;
      in >> master >> ct >> at >> interp;
      Engine& g = d_engines.emplace_back();
      std::string name = "ee" + std::to_string(e);
      g.notify.reset(new Notify(d_log, d_reject, name));
      g.ee.reset(new EqualityEngine(*d_env, sat, *g.notify, name, ct != 0, at != 0));
      g.notify->d_ee = g.ee.get();
      g.ee->addFunctionKind(Kind::APPLY_UF);
      if (interp) g.ee->addFunctionKind(Kind::ADD, true);
      if (master != "-")
      {
        Engine& m = d_engines[std::stoul(master)];
        m.notify->d_master = true;
        g.ee->setMasterEqualityEngine(m.ee.get());
      }
      return name;
    }
    Engine& g = d_engines[e];
    EqualityEngine& ee = *g.ee;
    if (op == "pfee")
    {
      g.pfee.reset(new ProofEqEngine(*d_env, ee));
      return "-";
    }
    if (op == "add" || op == "trigpred")
    {
      size_t i;
      in >> i;
      if (op == "add") ee.addTerm(live[i]);
      else ee.addTriggerPredicate(live[i]);
      return std::string(ee.hasTerm(live[i]) ? "1" : "0") + (ee.consistent() ? " c" : " i");
    }
    if (op == "trigterm" || op == "trigrep")
    {
      size_t i;
      std::string tag;
      in >> i >> tag;
      TheoryId t = theoryOf(tag);
      if (op == "trigterm")
      {
        ee.addTriggerTerm(live[i], t);
        return ee.consistent() ? "c" : "i";
      }
      if (!ee.hasTerm(live[i]) || !ee.isTriggerTerm(live[i], t)) return "-";
      return text(ee.getTriggerTermRepresentative(live[i], t));
    }
    if (op == "eq" || op == "pred")
    {
      if (inConflict(g)) return "-";
      size_t i;
      int pol;
      in >> i >> pol;
      Node lit = pol ? live[i] : live[i].notNode();
      d_keep.push_back(lit);
      bool r = op == "eq" ? ee.assertEquality(live[i], pol != 0, lit)
                          : ee.assertPredicate(live[i], pol != 0, lit);
      return std::string(r ? "1" : "0") + (ee.consistent() ? " c" : " i");
    }
    if (op == "query")
    {
      size_t i, j;
      in >> i >> j;
      TNode a = live[i], b = live[j];
      bool ha = ee.hasTerm(a), hb = ee.hasTerm(b);
      std::string s = std::string("has:") + (ha ? "1" : "0") + (hb ? "1" : "0");
      if (ha) s += " rep:" + text(ee.getRepresentative(a));
      if (hb) s += " rep:" + text(ee.getRepresentative(b));
      if (ha && hb)
      {
        s += std::string(" eq:") + (ee.areEqual(a, b) ? "1" : "0");
        s += std::string(" diseq:") + (ee.areDisequal(a, b, false) ? "1" : "0");
        s += std::string(" proven:") + (ee.areDisequal(a, b, true) ? "1" : "0");
      }
      return s + (ee.consistent() ? " c" : " i");
    }
    if (op == "explain" || op == "explainpred" || op == "conflict")
    {
      Node a, b, lit;
      bool pol = true;
      if (op == "conflict")
      {
        if (g.notify->d_conflict.empty() || ee.consistent()) return "-";
        a = g.notify->d_conflict[0];
        b = g.notify->d_conflict[1];
      }
      else if (op == "explain")
      {
        size_t i, j;
        int p;
        in >> i >> j >> p;
        a = live[i];
        b = live[j];
        pol = p != 0;
        if (!ee.hasTerm(a) || !ee.hasTerm(b)) return "-";
        if (pol ? !ee.areEqual(a, b) : !ee.areDisequal(a, b, true)) return "-";
        lit = pol ? a.eqNode(b) : a.eqNode(b).notNode();
      }
      else
      {
        size_t i;
        int p;
        in >> i >> p;
        a = live[i];
        pol = p != 0;
        if (!ee.hasTerm(a) || !ee.areEqual(a, d_nm.mkConst(pol))) return "-";
        lit = pol ? a : a.notNode();
      }
      std::vector<TNode> plain, proved;
      auto eqp = std::make_shared<EqProof>();
      if (op == "explainpred")
      {
        ee.explainPredicate(a, pol, plain);
        ee.explainPredicate(a, pol, proved, eqp.get());
      }
      else
      {
        ee.explainEquality(a, b, pol, plain);
        ee.explainEquality(a, b, pol, proved, eqp.get());
      }
      std::string s = list(plain) + " " + list(proved);
      if (!lit.isNull()) s += " lit:" + text(ee.mkExplainLit(lit));
      size_t budget = 300;
      std::string tree;
      showEqProof(*eqp, budget, tree);
      CDProof cdp(*d_env);
      Node conc = eqp->addToProof(&cdp);
      s += " eqp:" + tree + " conc:" + text(conc);
      if (!conc.isNull()) s += " pf:" + proofText(cdp.getProofFor(conc));
      return s;
    }
    if (op == "classes")
    {
      if (!ee.consistent()) return "-";
      std::string s;
      for (theory::eq::EqClassesIterator it(&ee); !it.isFinished(); ++it)
      {
        s += "{" + text(*it) + ":";
        for (theory::eq::EqClassIterator m(*it, &ee); !m.isFinished(); ++m) s += " " + text(*m);
        s += "}";
      }
      return s;
    }
    // ProofEqEngine
    ProofEqEngine* pfee = g.pfee.get();
    if (op == "fact")
    {
      if (inConflict(g)) return "-";
      std::string kind, tok;
      size_t n;
      in >> kind >> tok >> n;
      std::vector<Node> exp = lits(in, n, live);
      Node lit = literal(tok, live);
      std::vector<Node> trustArgs{mkTrustId(&d_nm, TrustId::THEORY_LEMMA), lit};
      Node conj = d_nm.mkAnd(exp);
      d_keep.push_back(conj);
      bool r;
      if (kind == "trans") r = pfee->assertFact(lit, cvc5::ProofRule::TRANS, exp, {});
      else if (kind == "trust") r = pfee->assertFact(lit, cvc5::ProofRule::TRUST, exp, trustArgs);
      else if (kind == "conj") r = pfee->assertFact(lit, cvc5::ProofRule::TRUST, conj, trustArgs);
      else if (kind == "buffer")
      {
        // (= a c) by TRANS, then its symmetric, which is the fact
        Node symm = lit[1].eqNode(lit[0]);
        d_keep.push_back(symm);
        ProofStepBuffer psb(d_checker.get());
        psb.addStep(cvc5::ProofRule::TRANS, exp, {}, lit);
        psb.addStep(cvc5::ProofRule::SYMM, {lit}, {}, symm);
        r = pfee->assertFact(symm, conj, psb);
      }
      else
      {
        CDProof* pg = new CDProof(*d_env, nullptr, "fact");
        d_generators.emplace_back(pg);
        pg->addStep(lit, cvc5::ProofRule::TRANS, exp, {});
        r = pfee->assertFact(lit, conj, pg);
      }
      return std::string(r ? "1" : "0") + (ee.consistent() ? " c" : " i");
    }
    if (op == "pexplain")
    {
      if (inConflict(g)) return "-";
      std::string tok;
      in >> tok;
      Node lit = literal(tok, live);
      if (!holds(ee, lit, true)) return "-";
      return keep(g, pfee->explain(lit));
    }
    if (op == "pconflict")
    {
      if (g.notify->d_conflict.empty() || ee.consistent()) return "-";
      Node lit = g.notify->d_conflict[0].eqNode(g.notify->d_conflict[1]);
      return keep(g, pfee->assertConflict(lit));
    }
    if (op == "pconflictstep" || op == "plemma")
    {
      if (inConflict(g)) return "-";
      std::string kind, conc;
      size_t n, m;
      in >> kind;
      if (op == "plemma") in >> conc;
      in >> n;
      std::vector<Node> exp = lits(in, n, live), noExplain;
      if (op == "plemma")
      {
        in >> m;
        noExplain = lits(in, m, live);
      }
      for (const Node& x : exp)
        if (std::find(noExplain.begin(), noExplain.end(), x) == noExplain.end() && !holds(ee, x, false))
          return "-";
      Node c = op == "pconflictstep" || conc == "F" ? d_nm.mkConst(false) : literal(conc, live);
      std::vector<Node> trustArgs{mkTrustId(&d_nm, TrustId::THEORY_LEMMA), c};
      ProofGenerator* pg = nullptr;
      if (kind == "gen")
      {
        CDProof* p = new CDProof(*d_env, nullptr, "lemma");
        d_generators.emplace_back(p);
        p->addStep(c, cvc5::ProofRule::TRUST, exp, trustArgs);
        pg = p;
      }
      TrustNode t;
      if (op == "pconflictstep")
        t = pg ? pfee->assertConflict(exp, pg)
               : pfee->assertConflict(cvc5::ProofRule::TRUST, exp, trustArgs);
      else if (pg)
        t = pfee->assertLemma(c, exp, noExplain, pg);
      else if (kind == "trans")
        t = pfee->assertLemma(c, cvc5::ProofRule::TRANS, exp, noExplain, {});
      else
        t = pfee->assertLemma(c, cvc5::ProofRule::TRUST, exp, noExplain, trustArgs);
      return keep(g, t);
    }
    return "unknown " + op;
  }

  // The literal written i (an atom) or ~i (its negation).
  Node literal(const std::string& tok, const std::vector<Node>& live)
  {
    if (tok[0] == '~') return live[std::stoul(tok.substr(1))].notNode();
    return live[std::stoul(tok)];
  }

  std::vector<Node> lits(std::istringstream& in, size_t n, const std::vector<Node>& live)
  {
    std::vector<Node> v;
    for (size_t k = 0; k < n; ++k)
    {
      std::string tok;
      in >> tok;
      v.push_back(literal(tok, live));
    }
    return v;
  }

  // Whether the engine can explain lit, or (when reflexive is set) whether
  // ProofEqEngine::explain can, which takes a reflexive equality as given.
  bool holds(EqualityEngine& ee, const Node& lit, bool reflexive)
  {
    bool pol = lit.getKind() != Kind::NOT;
    Node atom = pol ? lit : lit[0];
    if (atom.getKind() == Kind::EQUAL)
    {
      if (reflexive && pol && atom[0] == atom[1]) return true;
      if (!ee.hasTerm(atom[0]) || !ee.hasTerm(atom[1])) return false;
      return pol ? ee.areEqual(atom[0], atom[1]) : ee.areDisequal(atom[0], atom[1], true);
    }
    return ee.hasTerm(atom) && ee.areEqual(atom, d_nm.mkConst(pol));
  }

  std::string trustText(const TrustNode& t)
  {
    if (t.isNull()) return "null";
    std::shared_ptr<ProofNode> p = t.toProofNode();
    return std::string(kindName(t.getKind())) + " node:" + norm(t.getNode())
           + " proven:" + norm(t.getProven()) + " proof:" + proofText(p)
           + (p == nullptr ? "" : (p->isClosed() ? " closed" : " open"));
  }

  // Forgets the conflicts that a pop undid, which are not explained again.
  void popped()
  {
    size_t level = d_env->getContext()->getLevel();
    for (Engine& g : d_engines)
    {
      if (g.ee->consistent()) g.notify->d_conflict.clear();
      if (g.conflictLevel > static_cast<int>(level)) g.conflictLevel = -1;
    }
  }

  std::string keep(Engine& g, const TrustNode& t)
  {
    if (t.isNull()) return "null";
    if (t.getKind() == TrustNodeKind::CONFLICT)
      g.conflictLevel = static_cast<int>(d_env->getContext()->getLevel());
    d_trusts.push_back(t);
    return "#" + std::to_string(d_trusts.size() - 1) + " " + trustText(t);
  }

  NodeManager& d_nm;
  Options d_opts;
  std::unique_ptr<Env> d_env;
  std::unique_ptr<theory::builtin::TheoryBuiltinRewriter> d_builtin;
  std::unique_ptr<theory::booleans::TheoryBoolRewriter> d_boolean;
  std::unique_ptr<theory::uf::TheoryUfRewriter> d_uf;
  std::unique_ptr<theory::arith::OperatorElim> d_opElim;
  std::unique_ptr<theory::arith::ArithRewriter> d_arith;
  std::unique_ptr<StatisticsRegistry> d_stats;
  std::unique_ptr<ProofChecker> d_checker;
  std::unique_ptr<ProofNodeManager> d_pnm;
  std::unique_ptr<theory::builtin::BuiltinProofRuleChecker> d_builtinChecker;
  std::unique_ptr<TheoryProofStepBuffer> d_tpsb;
  std::vector<std::unique_ptr<theory::TrustSubstitutionMap>> d_tsms;
  std::unique_ptr<theory::booleans::BoolProofRuleChecker> d_boolChecker;
  std::unique_ptr<theory::uf::UfProofRuleChecker> d_ufChecker;
  std::unique_ptr<theory::quantifiers::QuantifiersProofRuleChecker> d_quantChecker;
  std::vector<size_t> d_satLevels;
  std::deque<Engine> d_engines;
  std::vector<std::unique_ptr<CDProof>> d_generators;
  std::vector<TrustNode> d_trusts;
  std::vector<Node> d_keep;
  TypeNode d_boundVarListType;
  std::vector<std::string> d_log;
  int d_reject = -1;
};

}  // namespace equality_cases
