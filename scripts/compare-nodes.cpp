// The cvc5 side of scripts/compare-nodes: runs a script of node operations
// on cvc5's own NodeManager, linked from the reference build's objects, and
// prints the id of each node it makes. examples/compare_nodes.rs is eikon's
// side. Each line of the script is one operation:
//
//   S <name> <sort>       mkDummySkolem(name, sort); push it
//   B <name> <sort>       mkBoundVar(name, sort); push it
//   C <0|1>               mkConst(bool); push it
//   Z <int>               mkConstInt(Rational(int)); push it
//   Q <num> <den>         mkConstReal(Rational(num, den)); push it
//   N <KIND> <i>...       mkNode(KIND, {live[i], ...}); push it
//   G <i> <0|1>           live[i].getType(check): the type's id, or E if it
//                         throws a TypeCheckingExceptionPrivate
//   Y <i> <0|1>           live[i].getTypeOrNull(check): the type's id, or
//                         null
//   D <i>                 drop live[i] (live[i] = live.back(); pop_back())
//   T F <s> <t>           mkFunctionType(s, t), dropped at once
//   T P <s> <t>           mkPredicateType({s, t}), dropped at once
//   T A <s> <t>           mkArrayType(s, t), dropped at once
//   T S|Q <s>             mkSetType or mkSequenceType(s), dropped at once
//   T N <name>            mkSort(name), dropped at once
//   K <i>                 live[i].isConst(): t or f
//   DT <n> <datatype>...  mkMutualDatatypeTypes of n datatypes, each
//                         <name> <c> <constructor>..., each constructor
//                         <name> <a> <selector>..., each selector
//                         <name> <sort>; first mkUnresolvedDatatypeSort of
//                         each name, in order. The sort @<k> is the k-th
//                         datatype of this DT: its own (addArgSelf) or
//                         another's unresolved sort. Prints the ids of the
//                         types made, which are D<m> from then on.
//   O C|T <s> <i>         push the constructor or tester of the i-th
//                         constructor of the datatype sort s (D<m> or P<s><t>)
//   O S <s> <i> <j>       push the selector of its j-th argument
//   O H <s> <i> <j>       push the shared selector of its j-th argument
//                         (getSharedSelector(s, j))
//   J <s> <i> <k>         getSelectorIndexInternal(live[k]) of the i-th
//                         constructor of s, where live[k] is a selector or
//                         shared selector of s, as idx=<n>
//   X <n> <t> <a> [<b>]   the properties of a type: its cardinality,
//                         cardinality class, well-foundedness, closed
//                         enumerability and isCardinalityLessThan(n), as
//                         card=<c> cc=<class> wf=t|f ce=t|f lt=t|f. The type
//                         is that of T <t> <a> [<b>] for t in FPASQ, and the
//                         sort a for t = "=".
//   M <t> <a> [<b>]       NodeManager::mkGroundTerm of that type; push it
//   V <t> <a> [<b>]       NodeManager::mkGroundValue of that type; push it
//   E <n> <t> <a> [<b>]   a TypeEnumerator of that type: the ids of its
//                         first n values, each dropped at once, and "end"
//                         if it finishes before
//   F <id> <i>...         sm->mkSkolemFunction(SkolemId::<id>, {live[i],
//                         ...}), the overload with a vector; push it
//   L <id> [<i>]          sm->mkSkolemFunction(SkolemId::<id>, live[i]),
//                         the overload with one node (without <i>, its
//                         default null node); push it
//   P <i>                 SkolemManager::mkPurifySkolem(live[i]); push it
//   I <id> <s> <i>...     sm->mkInternalSkolemFunction(InternalSkolemId::<id>,
//                         sort s, {live[i], ...}), without <i> its default
//                         empty vector; push it
//   W <i>                 SkolemManager::getOriginalForm(live[i]); push it
//   H <i>                 what the skolem manager knows of live[i]:
//                         <getId> n=<number of indices> <getIndices>...
//                         <getInternalId> abs=t|f <getUnpurifiedForm>
//
// F, L, P and I print the name of the skolem (its VarNameAttr) after its id.
//
// A sort is B (booleanType), I (integerType), R (realType), V<w>
// (mkBitVectorType(w)), A<s><t> (mkArrayType(s, t)), P<s><t>
// (mkTupleType({s, t})), for one-letter sorts s and t, D<m> (the m-th
// datatype declared) or U (a fresh mkSort()). Each pushing operation prints
// the id of its node, T the id of its type; D prints "-". The script's N may
// name children of any sort, so that the type checker sees ill-typed terms.
// N's children for a parameterized kind (APPLY_CONSTRUCTOR, APPLY_SELECTOR,
// APPLY_TESTER) begin with the operator.

#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/node.h"
#include "expr/node_manager.h"
#include "expr/node_manager_attributes.h"
#include "expr/skolem_manager.h"
#include "expr/type_node.h"
#include "theory/type_enumerator.h"
#include "util/cardinality.h"
#include "util/cardinality_class.h"
#include "util/rational.h"

using namespace cvc5::internal;

// the datatypes declared so far (D<m>)
static std::vector<TypeNode> datatypes;

static TypeNode sortOf(NodeManager& nm, const std::string& s)
{
  switch (s[0])
  {
    case 'B': return nm.booleanType();
    case 'I': return nm.integerType();
    case 'R': return nm.realType();
    case 'V': return nm.mkBitVectorType(std::stoul(s.substr(1)));
    case 'A':
    {
      // in order, as eikon makes them
      TypeNode index = sortOf(nm, s.substr(1, 1));
      TypeNode elem = sortOf(nm, s.substr(2));
      return NodeManager::mkArrayType(index, elem);
    }
    case 'P':
    {
      TypeNode first = sortOf(nm, s.substr(1, 1));
      TypeNode second = sortOf(nm, s.substr(2));
      return nm.mkTupleType({first, second});
    }
    case 'D': return datatypes[std::stoul(s.substr(1))];
    default: return nm.mkSort();
  }
}

// The type of an X or M operation (and of T but T N): t is one of FPASQ, or
// "=" for the sort a.
static TypeNode typeOf(NodeManager& nm,
                       const std::string& t,
                       const std::string& a,
                       const std::string& b)
{
  if (t == "=")
  {
    return sortOf(nm, a);
  }
  // The sorts are made in order (C++ leaves the order of arguments'
  // evaluation unspecified; Rust's is left to right).
  TypeNode sa = sortOf(nm, a);
  TypeNode sb = b.empty() ? TypeNode() : sortOf(nm, b);
  switch (t[0])
  {
    case 'F': return nm.mkFunctionType(sa, sb);
    case 'P': return nm.mkPredicateType({sa, sb});
    case 'A': return NodeManager::mkArrayType(sa, sb);
    case 'S': return nm.mkSetType(sa);
    default: return nm.mkSequenceType(sa);
  }
}

static Kind kindOf(const std::string& k)
{
  static const std::map<std::string, Kind> kinds = {
      {"NOT", Kind::NOT},
      {"AND", Kind::AND},
      {"OR", Kind::OR},
      {"XOR", Kind::XOR},
      {"IMPLIES", Kind::IMPLIES},
      {"EQUAL", Kind::EQUAL},
      {"DISTINCT", Kind::DISTINCT},
      {"ITE", Kind::ITE},
      {"ADD", Kind::ADD},
      {"MULT", Kind::MULT},
      {"SUB", Kind::SUB},
      {"NEG", Kind::NEG},
      {"LT", Kind::LT},
      {"LEQ", Kind::LEQ},
      {"BITVECTOR_ADD", Kind::BITVECTOR_ADD},
      {"BITVECTOR_AND", Kind::BITVECTOR_AND},
      {"BITVECTOR_NOT", Kind::BITVECTOR_NOT},
      {"SELECT", Kind::SELECT},
      {"STORE", Kind::STORE},
      {"APPLY_CONSTRUCTOR", Kind::APPLY_CONSTRUCTOR},
      {"APPLY_SELECTOR", Kind::APPLY_SELECTOR},
      {"APPLY_TESTER", Kind::APPLY_TESTER},
      {"SEXPR", Kind::SEXPR},
  };
  return kinds.at(k);
}

static cvc5::SkolemId skolemIdOf(const std::string& id)
{
  static const std::map<std::string, cvc5::SkolemId> ids = {
      {"PURIFY", cvc5::SkolemId::PURIFY},
      {"ARRAY_DEQ_DIFF", cvc5::SkolemId::ARRAY_DEQ_DIFF},
      {"BV_EMPTY", cvc5::SkolemId::BV_EMPTY},
      {"DIV_BY_ZERO", cvc5::SkolemId::DIV_BY_ZERO},
      {"INT_DIV_BY_ZERO", cvc5::SkolemId::INT_DIV_BY_ZERO},
      {"MOD_BY_ZERO", cvc5::SkolemId::MOD_BY_ZERO},
      {"ARITH_VTS_DELTA", cvc5::SkolemId::ARITH_VTS_DELTA},
      {"ARITH_VTS_DELTA_FREE", cvc5::SkolemId::ARITH_VTS_DELTA_FREE},
      {"STRINGS_NUM_OCCUR", cvc5::SkolemId::STRINGS_NUM_OCCUR},
      {"STRINGS_OCCUR_INDEX", cvc5::SkolemId::STRINGS_OCCUR_INDEX},
      {"STRINGS_NUM_OCCUR_RE", cvc5::SkolemId::STRINGS_NUM_OCCUR_RE},
      {"STRINGS_OCCUR_INDEX_RE", cvc5::SkolemId::STRINGS_OCCUR_INDEX_RE},
      {"STRINGS_DEQ_DIFF", cvc5::SkolemId::STRINGS_DEQ_DIFF},
      {"STRINGS_REPLACE_ALL_RESULT", cvc5::SkolemId::STRINGS_REPLACE_ALL_RESULT},
      {"STRINGS_REPLACE_RE_ALL_RESULT",
       cvc5::SkolemId::STRINGS_REPLACE_RE_ALL_RESULT},
      {"STRINGS_ITOS_RESULT", cvc5::SkolemId::STRINGS_ITOS_RESULT},
      {"STRINGS_STOI_RESULT", cvc5::SkolemId::STRINGS_STOI_RESULT},
      {"STRINGS_STOI_NON_DIGIT", cvc5::SkolemId::STRINGS_STOI_NON_DIGIT},
      {"RE_UNFOLD_POS_COMPONENT", cvc5::SkolemId::RE_UNFOLD_POS_COMPONENT},
  };
  return ids.at(id);
}

static InternalSkolemId internalSkolemIdOf(const std::string& id)
{
  static const std::map<std::string, InternalSkolemId> ids = {
      {"SEQ_MODEL_BASE_ELEMENT", InternalSkolemId::SEQ_MODEL_BASE_ELEMENT},
      {"IEVAL_NONE", InternalSkolemId::IEVAL_NONE},
      {"IEVAL_SOME", InternalSkolemId::IEVAL_SOME},
      {"SYGUS_ANY_CONSTANT", InternalSkolemId::SYGUS_ANY_CONSTANT},
      {"QUANTIFIERS_SYNTH_FUN_EMBED",
       InternalSkolemId::QUANTIFIERS_SYNTH_FUN_EMBED},
  };
  return ids.at(id);
}

int main()
{
  NodeManager nm;
  SkolemManager* sm = nm.getSkolemManager();
  std::vector<Node> live;
  std::string line;
  while (std::getline(std::cin, line))
  {
    std::istringstream in(line);
    std::string op;
    in >> op;
    if (op == "D")
    {
      size_t i;
      in >> i;
      live[i] = live.back();
      live.pop_back();
      std::cout << "-\n";
      continue;
    }
    if (op == "G" || op == "Y")
    {
      size_t i;
      int check;
      in >> i >> check;
      if (op == "Y")
      {
        TypeNode tn = live[i].getTypeOrNull(check != 0);
        if (tn.isNull())
        {
          std::cout << "null\n";
        }
        else
        {
          std::cout << tn.getId() << "\n";
        }
        continue;
      }
      try
      {
        TypeNode tn = live[i].getType(check != 0);
        std::cout << tn.getId() << "\n";
      }
      catch (TypeCheckingExceptionPrivate& e)
      {
        std::cout << "E\n";
      }
      continue;
    }
    if (op == "J")
    {
      std::string sort;
      size_t i, k;
      in >> sort >> i >> k;
      std::cout << "idx="
                << sortOf(nm, sort).getDType()[i].getSelectorIndexInternal(live[k])
                << "\n";
      continue;
    }
    if (op == "K")
    {
      size_t i;
      in >> i;
      std::cout << (live[i].isConst() ? "t" : "f") << "\n";
      continue;
    }
    if (op == "DT")
    {
      size_t n;
      in >> n;
      std::vector<std::string> names;
      std::vector<std::vector<std::pair<std::string,
                                        std::vector<std::pair<std::string,
                                                              std::string>>>>>
          specs;
      for (size_t k = 0; k < n; k++)
      {
        std::string name;
        size_t c;
        in >> name >> c;
        names.push_back(name);
        specs.emplace_back();
        for (size_t i = 0; i < c; i++)
        {
          std::string cname;
          size_t a;
          in >> cname >> a;
          specs.back().emplace_back(cname,
                                    std::vector<std::pair<std::string,
                                                          std::string>>());
          for (size_t j = 0; j < a; j++)
          {
            std::string sname, sort;
            in >> sname >> sort;
            specs.back().back().second.emplace_back(sname, sort);
          }
        }
      }
      std::vector<TypeNode> unresolved;
      for (const std::string& name : names)
      {
        unresolved.push_back(nm.mkUnresolvedDatatypeSort(name));
      }
      std::vector<DType> dts;
      for (size_t k = 0; k < n; k++)
      {
        DType dt(names[k]);
        for (const auto& [cname, args] : specs[k])
        {
          std::shared_ptr<DTypeConstructor> c =
              std::make_shared<DTypeConstructor>(cname);
          for (const auto& [sname, sort] : args)
          {
            if (sort[0] != '@')
            {
              c->addArg(sname, sortOf(nm, sort));
            }
            else if (std::stoul(sort.substr(1)) == k)
            {
              c->addArgSelf(sname);
            }
            else
            {
              c->addArg(sname, unresolved[std::stoul(sort.substr(1))]);
            }
          }
          dt.addConstructor(c);
        }
        dts.push_back(dt);
      }
      std::vector<TypeNode> types = nm.mkMutualDatatypeTypes(dts);
      for (size_t k = 0; k < types.size(); k++)
      {
        std::cout << (k > 0 ? " " : "") << types[k].getId();
        datatypes.push_back(types[k]);
      }
      std::cout << "\n";
      continue;
    }
    if (op == "T")
    {
      std::string t, a, b;
      in >> t >> a >> b;
      TypeNode tn = t[0] == 'N' ? nm.mkSort(a) : typeOf(nm, t, a, b);
      std::cout << tn.getId() << "\n";
      continue;
    }
    if (op == "X")
    {
      size_t lt;
      std::string t, a, b;
      in >> lt >> t >> a >> b;
      TypeNode tn = typeOf(nm, t, a, b);
      Cardinality card = tn.getCardinality();
      CardinalityClass cc = tn.getCardinalityClass();
      bool wf = tn.isWellFounded();
      bool ce = tn.isClosedEnumerable();
      bool less = tn.isCardinalityLessThan(lt);
      // A large finite cardinality is printed as "large": cvc5 prints it
      // as 2^64, which is not its cardinality, and eikon, which does not copy
      // that bug, as ">= 2^64" (docs/cvc5-changes.md, "Printing a large
      // finite cardinality").
      std::cout << "card=";
      if (card.isLargeFinite())
      {
        std::cout << "large";
      }
      else
      {
        std::cout << card;
      }
      std::cout << " cc=" << cc << " wf=" << (wf ? "t" : "f")
                << " ce=" << (ce ? "t" : "f") << " lt=" << (less ? "t" : "f")
                << "\n";
      continue;
    }
    if (op == "E")
    {
      size_t count;
      std::string t, a, b;
      in >> count >> t >> a >> b;
      theory::TypeEnumerator te(typeOf(nm, t, a, b));
      std::string sep;
      for (size_t k = 0; k < count; ++k)
      {
        if (te.isFinished())
        {
          std::cout << sep << "end";
          break;
        }
        std::cout << sep << (*te).getId();
        sep = " ";
        ++te;
      }
      std::cout << "\n";
      continue;
    }
    if (op == "H")
    {
      size_t i;
      in >> i;
      const Node& k = live[i];
      std::vector<Node> indices = sm->getIndices(k);
      std::cout << sm->getId(k) << " n=" << indices.size();
      for (const Node& x : indices)
      {
        std::cout << " " << x.getId();
      }
      std::cout << " " << sm->getInternalId(k)
                << " abs=" << (sm->isAbstractValue(k) ? "t" : "f") << " "
                << SkolemManager::getUnpurifiedForm(k).getId() << "\n";
      continue;
    }
    Node n;
    bool named = op == "F" || op == "L" || op == "P" || op == "I";
    if (op == "F" || op == "L" || op == "I")
    {
      std::string id, sort;
      in >> id;
      if (op == "I")
      {
        in >> sort;
      }
      std::vector<Node> children;
      size_t i;
      while (in >> i)
      {
        children.push_back(live[i]);
      }
      if (op == "F")
      {
        n = sm->mkSkolemFunction(skolemIdOf(id), children);
      }
      else if (op == "L")
      {
        n = children.empty() ? sm->mkSkolemFunction(skolemIdOf(id))
                             : sm->mkSkolemFunction(skolemIdOf(id), children[0]);
      }
      else
      {
        n = children.empty()
                ? sm->mkInternalSkolemFunction(internalSkolemIdOf(id),
                                               sortOf(nm, sort))
                : sm->mkInternalSkolemFunction(
                    internalSkolemIdOf(id), sortOf(nm, sort), children);
      }
    }
    else if (op == "P" || op == "W")
    {
      size_t i;
      in >> i;
      n = op == "P" ? SkolemManager::mkPurifySkolem(live[i])
                    : SkolemManager::getOriginalForm(live[i]);
    }
    else if (op == "M" || op == "V")
    {
      std::string t, a, b;
      in >> t >> a >> b;
      n = op == "M" ? NodeManager::mkGroundTerm(typeOf(nm, t, a, b))
                    : NodeManager::mkGroundValue(typeOf(nm, t, a, b));
    }
    else if (op == "S" || op == "B")
    {
      std::string name, sort;
      in >> name >> sort;
      n = op == "S" ? sm->mkDummySkolem(name, sortOf(nm, sort))
                    : NodeManager::mkBoundVar(name, sortOf(nm, sort));
    }
    else if (op == "O")
    {
      std::string t, sort;
      size_t i, j;
      in >> t >> sort >> i;
      TypeNode dtt = sortOf(nm, sort);
      const DTypeConstructor& c = dtt.getDType()[i];
      if (t == "C")
      {
        n = c.getConstructor();
      }
      else if (t == "T")
      {
        n = c.getTester();
      }
      else if (t == "H")
      {
        in >> j;
        n = c.getSharedSelector(dtt, j);
      }
      else
      {
        in >> j;
        n = c.getSelector(j);
      }
    }
    else if (op == "C")
    {
      int b;
      in >> b;
      n = nm.mkConst(b != 0);
    }
    else if (op == "Z")
    {
      long z;
      in >> z;
      n = nm.mkConstInt(Rational(z));
    }
    else if (op == "Q")
    {
      long num, den;
      in >> num >> den;
      n = nm.mkConstReal(Rational(num, den));
    }
    else
    {
      std::string k;
      in >> k;
      std::vector<Node> children;
      size_t i;
      while (in >> i)
      {
        children.push_back(live[i]);
      }
      n = nm.mkNode(kindOf(k), children);
    }
    std::cout << n.getId();
    if (named)
    {
      std::cout << " " << n.getAttribute(expr::VarNameAttr());
    }
    std::cout << "\n";
    live.push_back(n);
  }
  // before the NodeManager goes
  datatypes.clear();
  return 0;
}
