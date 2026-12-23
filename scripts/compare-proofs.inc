static cvc5::ProofRule proofRuleOf(const std::string& s) {
  if(s=="ASSUME")return cvc5::ProofRule::ASSUME;
  if(s=="SCOPE")return cvc5::ProofRule::SCOPE;
  if(s=="SUBS")return cvc5::ProofRule::SUBS;
  if(s=="MACRO_REWRITE")return cvc5::ProofRule::MACRO_REWRITE;
  if(s=="EVALUATE")return cvc5::ProofRule::EVALUATE;
  if(s=="DISTINCT_VALUES")return cvc5::ProofRule::DISTINCT_VALUES;
  if(s=="ACI_NORM")return cvc5::ProofRule::ACI_NORM;
  if(s=="ABSORB")return cvc5::ProofRule::ABSORB;
  if(s=="MACRO_SR_EQ_INTRO")return cvc5::ProofRule::MACRO_SR_EQ_INTRO;
  if(s=="MACRO_SR_PRED_ELIM")return cvc5::ProofRule::MACRO_SR_PRED_ELIM;
  if(s=="ANNOTATE")return cvc5::ProofRule::ANNOTATE;
  if(s=="TRUST_THEORY_REWRITE")return cvc5::ProofRule::TRUST_THEORY_REWRITE;
  if(s=="MACRO_SR_PRED_INTRO")return cvc5::ProofRule::MACRO_SR_PRED_INTRO;
  if(s=="MACRO_SR_PRED_TRANSFORM")return cvc5::ProofRule::MACRO_SR_PRED_TRANSFORM;
  if(s=="THEORY_REWRITE")return cvc5::ProofRule::THEORY_REWRITE;
  if(s=="TRUST")return cvc5::ProofRule::TRUST;
  if(s=="SAT_REFUTATION")return cvc5::ProofRule::SAT_REFUTATION;
  if(s=="DRAT_REFUTATION")return cvc5::ProofRule::DRAT_REFUTATION;
  if(s=="SAT_EXTERNAL_PROVE")return cvc5::ProofRule::SAT_EXTERNAL_PROVE;
  if(s=="RESOLUTION")return cvc5::ProofRule::RESOLUTION;
  if(s=="CHAIN_RESOLUTION")return cvc5::ProofRule::CHAIN_RESOLUTION;
  if(s=="FACTORING")return cvc5::ProofRule::FACTORING;
  if(s=="REORDERING")return cvc5::ProofRule::REORDERING;
  if(s=="CHAIN_M_RESOLUTION")return cvc5::ProofRule::CHAIN_M_RESOLUTION;
  if(s=="SPLIT")return cvc5::ProofRule::SPLIT;
  if(s=="EQ_RESOLVE")return cvc5::ProofRule::EQ_RESOLVE;
  if(s=="MODUS_PONENS")return cvc5::ProofRule::MODUS_PONENS;
  if(s=="NOT_NOT_ELIM")return cvc5::ProofRule::NOT_NOT_ELIM;
  if(s=="CONTRA")return cvc5::ProofRule::CONTRA;
  if(s=="AND_ELIM")return cvc5::ProofRule::AND_ELIM;
  if(s=="AND_INTRO")return cvc5::ProofRule::AND_INTRO;
  if(s=="NOT_OR_ELIM")return cvc5::ProofRule::NOT_OR_ELIM;
  if(s=="IMPLIES_ELIM")return cvc5::ProofRule::IMPLIES_ELIM;
  if(s=="NOT_IMPLIES_ELIM1")return cvc5::ProofRule::NOT_IMPLIES_ELIM1;
  if(s=="NOT_IMPLIES_ELIM2")return cvc5::ProofRule::NOT_IMPLIES_ELIM2;
  if(s=="EQUIV_ELIM1")return cvc5::ProofRule::EQUIV_ELIM1;
  if(s=="EQUIV_ELIM2")return cvc5::ProofRule::EQUIV_ELIM2;
  if(s=="NOT_EQUIV_ELIM1")return cvc5::ProofRule::NOT_EQUIV_ELIM1;
  if(s=="NOT_EQUIV_ELIM2")return cvc5::ProofRule::NOT_EQUIV_ELIM2;
  if(s=="XOR_ELIM1")return cvc5::ProofRule::XOR_ELIM1;
  if(s=="XOR_ELIM2")return cvc5::ProofRule::XOR_ELIM2;
  if(s=="NOT_XOR_ELIM1")return cvc5::ProofRule::NOT_XOR_ELIM1;
  if(s=="NOT_XOR_ELIM2")return cvc5::ProofRule::NOT_XOR_ELIM2;
  if(s=="ITE_ELIM1")return cvc5::ProofRule::ITE_ELIM1;
  if(s=="ITE_ELIM2")return cvc5::ProofRule::ITE_ELIM2;
  if(s=="NOT_ITE_ELIM1")return cvc5::ProofRule::NOT_ITE_ELIM1;
  if(s=="NOT_ITE_ELIM2")return cvc5::ProofRule::NOT_ITE_ELIM2;
  if(s=="NOT_AND")return cvc5::ProofRule::NOT_AND;
  if(s=="CNF_AND_POS")return cvc5::ProofRule::CNF_AND_POS;
  if(s=="CNF_AND_NEG")return cvc5::ProofRule::CNF_AND_NEG;
  if(s=="CNF_OR_POS")return cvc5::ProofRule::CNF_OR_POS;
  if(s=="CNF_OR_NEG")return cvc5::ProofRule::CNF_OR_NEG;
  if(s=="CNF_IMPLIES_POS")return cvc5::ProofRule::CNF_IMPLIES_POS;
  if(s=="CNF_IMPLIES_NEG1")return cvc5::ProofRule::CNF_IMPLIES_NEG1;
  if(s=="CNF_IMPLIES_NEG2")return cvc5::ProofRule::CNF_IMPLIES_NEG2;
  if(s=="CNF_EQUIV_POS1")return cvc5::ProofRule::CNF_EQUIV_POS1;
  if(s=="CNF_EQUIV_POS2")return cvc5::ProofRule::CNF_EQUIV_POS2;
  if(s=="CNF_EQUIV_NEG1")return cvc5::ProofRule::CNF_EQUIV_NEG1;
  if(s=="CNF_EQUIV_NEG2")return cvc5::ProofRule::CNF_EQUIV_NEG2;
  if(s=="CNF_XOR_POS1")return cvc5::ProofRule::CNF_XOR_POS1;
  if(s=="CNF_XOR_POS2")return cvc5::ProofRule::CNF_XOR_POS2;
  if(s=="CNF_XOR_NEG1")return cvc5::ProofRule::CNF_XOR_NEG1;
  if(s=="CNF_XOR_NEG2")return cvc5::ProofRule::CNF_XOR_NEG2;
  if(s=="CNF_ITE_POS1")return cvc5::ProofRule::CNF_ITE_POS1;
  if(s=="CNF_ITE_POS2")return cvc5::ProofRule::CNF_ITE_POS2;
  if(s=="CNF_ITE_POS3")return cvc5::ProofRule::CNF_ITE_POS3;
  if(s=="CNF_ITE_NEG1")return cvc5::ProofRule::CNF_ITE_NEG1;
  if(s=="CNF_ITE_NEG2")return cvc5::ProofRule::CNF_ITE_NEG2;
  if(s=="CNF_ITE_NEG3")return cvc5::ProofRule::CNF_ITE_NEG3;
  if(s=="REFL")return cvc5::ProofRule::REFL;
  if(s=="SYMM")return cvc5::ProofRule::SYMM;
  if(s=="TRANS")return cvc5::ProofRule::TRANS;
  if(s=="CONG")return cvc5::ProofRule::CONG;
  if(s=="NARY_CONG")return cvc5::ProofRule::NARY_CONG;
  if(s=="PAIRWISE_CONG")return cvc5::ProofRule::PAIRWISE_CONG;
  if(s=="TRUE_INTRO")return cvc5::ProofRule::TRUE_INTRO;
  if(s=="TRUE_ELIM")return cvc5::ProofRule::TRUE_ELIM;
  if(s=="FALSE_INTRO")return cvc5::ProofRule::FALSE_INTRO;
  if(s=="FALSE_ELIM")return cvc5::ProofRule::FALSE_ELIM;
  if(s=="HO_CONG")return cvc5::ProofRule::HO_CONG;
  if(s=="UBV_TO_INT_RANGE")return cvc5::ProofRule::UBV_TO_INT_RANGE;
  if(s=="SKOLEM_INTRO")return cvc5::ProofRule::SKOLEM_INTRO;
  if(s=="INSTANTIATE")return cvc5::ProofRule::INSTANTIATE;
  if(s=="ALPHA_EQUIV")return cvc5::ProofRule::ALPHA_EQUIV;
  if(s=="QUANT_VAR_REORDERING")return cvc5::ProofRule::QUANT_VAR_REORDERING;
  if(s=="CONCAT_SPLIT")return cvc5::ProofRule::CONCAT_SPLIT;
  if(s=="CONCAT_CSPLIT")return cvc5::ProofRule::CONCAT_CSPLIT;
  if(s=="CONCAT_LPROP")return cvc5::ProofRule::CONCAT_LPROP;
  if(s=="CONCAT_CPROP")return cvc5::ProofRule::CONCAT_CPROP;
  if(s=="UNKNOWN")return cvc5::ProofRule::UNKNOWN;
  throw std::runtime_error("unknown proof rule");
}
// Proof infrastructure fixtures/protocol; included by compare-nodes.cpp.
// The callbacks test framework dispatch, not production SMT proof rules.
static TrustId trustIdOf(const std::string& s) {
  if(s=="NONE")return TrustId::NONE;
  if(s=="PREPROCESSED_INPUT")return TrustId::PREPROCESSED_INPUT;
  if(s=="THEORY_LEMMA")return TrustId::THEORY_LEMMA;
  if(s=="BV_BITBLAST_CONFLICT")return TrustId::BV_BITBLAST_CONFLICT;
  if(s=="FLATTENING_REWRITE")return TrustId::FLATTENING_REWRITE;
  if(s=="SUBS_MAP")return TrustId::SUBS_MAP;
  if(s=="SUBS_EQ")return TrustId::SUBS_EQ;
  if(s=="STRINGS_PP_STATIC_REWRITE")return TrustId::STRINGS_PP_STATIC_REWRITE;
  if(s=="UNKNOWN_PREPROCESS_LEMMA")return TrustId::UNKNOWN_PREPROCESS_LEMMA;
  throw std::runtime_error("unknown trust identifier");
}
static void proofArgument(std::ostream& out,cvc5::ProofRule rule,size_t index,Node n) {
  if(index==0 && rule==cvc5::ProofRule::TRUST){TrustId id; if(!getTrustId(n,id))throw std::runtime_error("trust arg");out<<"trust:"<<id;}
  else if(index==0 && rule==cvc5::ProofRule::THEORY_REWRITE){cvc5::ProofRewriteRule id;if(!rewriter::getRewriteRule(n,id))throw std::runtime_error("rewrite arg");out<<"rewrite:"<<id;}
  else out<<n.getId();
}
class FrameworkRuleChecker : public ProofRuleChecker {
 public:
  FrameworkRuleChecker(NodeManager* nm,theory::Rewriter* rr,bool fail):ProofRuleChecker(nm),rr(rr),fail(fail){}
 protected:
  Node checkInternal(cvc5::ProofRule r,const std::vector<Node>& c,const std::vector<Node>& a) override {
    using PR=cvc5::ProofRule;NodeManager* nm=nodeManager();
    if(fail)return Node::null();
    if((r==PR::TRUST||r==PR::THEORY_REWRITE) && a.size()>=2)return a[1];
    if(r==PR::SPLIT && c.empty() && a.size()==1)return a[0].orNode(a[0].notNode());
    if(r==PR::CONTRA && c.size()==2 && c[1].getKind()==Kind::NOT && c[0]==c[1][0])return nm->mkConst(false);
    if(r==PR::REFL && c.empty() && a.size()==1)return a[0].eqNode(a[0]);
    if(r==PR::SYMM && c.size()==1 && a.empty()){
      bool pol=c[0].getKind()!=Kind::NOT;Node e=pol?c[0]:c[0][0];if(e.getKind()!=Kind::EQUAL)return Node::null();
      Node n=e[1].eqNode(e[0]);return pol?n:n.notNode();
    }
    if(r==PR::TRANS && c.size()>=2 && a.empty()){
      for(size_t i=0;i<c.size();++i)if(c[i].getKind()!=Kind::EQUAL || (i && c[i-1][1]!=c[i][0]))return Node::null();
      return c[0][0].eqNode(c.back()[1]);
    }
    if(r==PR::SCOPE && c.size()==1){
      if(a.empty())return c[0];Node ante=a.size()==1?a[0]:nm->mkNode(Kind::AND,a);
      return c[0].isConst()&&!c[0].getConst<bool>()?ante.notNode():nm->mkNode(Kind::IMPLIES,ante,c[0]);
    }
    if(r==PR::MACRO_SR_PRED_INTRO && c.empty() && a.size()==1 && rr->rewrite(a[0])==nm->mkConst(true))return a[0];
    if(r==PR::MACRO_SR_PRED_TRANSFORM && c.size()==1 && a.size()==1 && rr->rewrite(c[0])==rr->rewrite(a[0]))return a[0];
    return Node::null();
  }
 private:theory::Rewriter* rr;bool fail;
};
// Env's proof manager is normally supplied by PfManager. This fixture gives
// the real CDProof the already constructed manager, without solver startup.
struct EnvProofManager {using Member=ProofNodeManager* Env::*;};
EnvProofManager::Member envProofManager(EnvProofManager);
template<EnvProofManager::Member M>struct EnvProofAccess {friend EnvProofManager::Member envProofManager(EnvProofManager){return M;}};
template struct EnvProofAccess<&Env::d_proofNodeManager>;
// Env::finishInit, private (SolverEngine calls it), which makes the
// evaluators since cvc5 e85ea89d (#13381).
struct EnvFinishInit {using Member=void (Env::*)(smt::PfManager*);};
EnvFinishInit::Member envFinishInit(EnvFinishInit);
template<EnvFinishInit::Member M>struct EnvFinishAccess {friend EnvFinishInit::Member envFinishInit(EnvFinishInit){return M;}};
template struct EnvFinishAccess<&Env::finishInit>;
class TableGenerator : public ProofGenerator {
 public:
  std::map<Node,Pf> proofs;
  std::vector<Node> calls;
  Pf getProofFor(Node f) override {calls.push_back(f);auto it=proofs.find(f);return it==proofs.end()?nullptr:it->second;}
  bool hasProofFor(Node f) override{return proofs.find(f)!=proofs.end();}
  std::string identify() const override{return "TableGenerator";}
};
class ReplacePost : public ProofNodeUpdaterCallback {
 public:
  explicit ReplacePost(Pf replacement) : d_replacement(std::move(replacement)) {}

  bool shouldUpdatePost(Pf, const std::vector<Node>&) override {
    return d_replacement != nullptr;
  }

  bool updatePost(Node, cvc5::ProofRule, const std::vector<Node>&,
                  const std::vector<Node>&, CDProof* cdp) override {
    return cdp->addProof(std::move(d_replacement));
  }

 private:
  Pf d_replacement;
};

struct ProofCases {
  Options opts;ProofChecker pc;ProofNodeManager pnm;FrameworkRuleChecker normal,fail;
  theory::booleans::BoolProofRuleChecker boolean;
  theory::uf::UfProofRuleChecker uf;
  RtfTermContext rtf;
  std::vector<Pf> proofs,idRoots;std::map<const ProofNode*,size_t> ids;
  NodeManager& nm;theory::Rewriter& rr;
  std::unique_ptr<Env> dbEnv;
  cvc5::context::Context dbContext;
  std::vector<std::unique_ptr<CDProof>> dbs;
  std::vector<std::unique_ptr<ProofStepBuffer>> buffers;
  std::vector<std::unique_ptr<ProofGenerator>> generators;
  std::vector<TrustNode> trusts;
  void ensureEnv(){if(!dbEnv){dbEnv=std::make_unique<Env>(&nm,&opts);(dbEnv.get()->*envFinishInit(EnvFinishInit()))(nullptr);dbEnv.get()->*envProofManager(EnvProofManager())=&pnm;}const_cast<Options&>(dbEnv->getOptions()).copyValues(opts);}
  ProofCases(NodeManager& nm,theory::Rewriter& rr,StatisticsRegistry& sr):pc(sr,options::ProofCheckMode::NONE),pnm(&nm,opts,&rr,&pc),normal(&nm,&rr,false),fail(&nm,&rr,true),boolean(&nm),uf(&nm),nm(nm),rr(rr){}
  static const char* tf(bool b){return b?"true":"false";}
  size_t id(const Pf& p){auto it=ids.find(p.get());if(it!=ids.end())return it->second;size_t i=ids.size();ids[p.get()]=i;idRoots.push_back(p);return i;}
  void describe(const Pf& p){
    std::cout<<"pf= n"<<id(p)<<" "<<p->getRule()<<" "<<p->getResult().getId()<<" closed:"<<tf(p->isClosed())<<" children:";
    for(auto& c:p->getChildren())std::cout<<" n"<<id(c);
    std::vector<Node>a=p->getArguments();if(p->getRule()==cvc5::ProofRule::SCOPE)std::sort(a.begin(),a.end());
    std::cout<<" args:";for(size_t i=0;i<a.size();++i){std::cout<<" ";proofArgument(std::cout,p->getRule(),i,a[i]);}std::cout<<"\n";
  }
  void op(const std::string& cmd,std::istringstream& in,std::vector<Node>& live){
    std::string action;in>>action;
    auto term=[&](const std::string& s){return s=="-"?Node::null():live[std::stoul(s)];};
    auto policy=[](const std::string& s){return s=="ALWAYS"?CDPOverwrite::ALWAYS:s=="NEVER"?CDPOverwrite::NEVER:CDPOverwrite::ASSUME_ONLY;};
    if(cmd=="TN") {
      auto gen=[&](const std::string& s)->ProofGenerator*{return s=="-"?nullptr:generators[std::stoul(s)].get();};
      size_t t;std::string g,a,b,kind;
      if(action=="null")trusts.push_back(TrustNode::null());
      else if(action=="build"){in>>kind>>a>>b>>g;TrustNode n;if(kind=="CONFLICT")n=TrustNode::mkTrustConflict(term(a),gen(g));else if(kind=="LEMMA")n=TrustNode::mkTrustLemma(term(a),gen(g));else if(kind=="PROP_EXP")n=TrustNode::mkTrustPropExp(term(a),term(b),gen(g));else if(kind=="REWRITE")n=TrustNode::mkTrustRewrite(term(a),term(b),gen(g));else throw std::runtime_error("trust node kind");trusts.push_back(n);}
      else if(action=="replace"){in>>t>>g;trusts.push_back(TrustNode::mkReplaceGenTrustNode(trusts[t],gen(g)));}
      else if(action=="info"){in>>t;auto& n=trusts[t];std::cout<<"tn= "<<n.getKind()<<" "<<n.getProven().getId()<<" node: "<<(n.isNull()?0:n.getNode().getId())<<" gen:"<<n.identifyGenerator()<<"\n";return;}
      else if(action=="proof"){in>>t;Pf p=trusts[t].toProofNode();if(p){std::cout<<"pf= n"<<id(p)<<"\n";proofs.push_back(p);}else std::cout<<"pf= null\n";return;}
      else if(action=="closed"){int req;in>>t>>req;trusts[t].debugCheckClosed(opts,"fixture","fixture",req!=0);}
      else if(action=="print"){in>>t;std::cout<<"p= "<<trusts[t]<<"\n";return;}
      else throw std::runtime_error("trust node command");std::cout<<"-\n";return;
    }
    if(cmd=="DB") {
      ensureEnv();size_t e;std::string fact,rule,pol;
      if(action=="new"){int bound,sym;std::string name;in>>bound>>sym>>name;dbs.push_back(std::make_unique<CDProof>(*dbEnv,bound?&dbContext:nullptr,name,sym!=0));}
      else if(action=="lazy"||action=="chain"){int bound,a,b;std::string gen,name;in>>bound>>a>>b>>gen>>name;ProofGenerator* pg=gen=="-"?nullptr:generators[std::stoul(gen)].get();if(action=="lazy")dbs.push_back(std::make_unique<LazyCDProof>(*dbEnv,pg,bound?&dbContext:nullptr,name,a!=0,b!=0));else dbs.push_back(std::make_unique<LazyCDProofChain>(*dbEnv,a!=0,bound?&dbContext:nullptr,pg,b!=0,name));}
      else if(action=="push")dbContext.push();
      else if(action=="pop")dbContext.pop();
      else if(action=="state"){in>>e>>fact;auto& d=*dbs[e];Node n=term(fact);std::cout<<"db= size:"<<d.getNumProofNodes()<<" fact:"<<tf(d.hasFact(n))<<" step:"<<tf(d.hasStep(n))<<" direct:"<<tf(d.getProof(n)!=nullptr)<<" name:"<<d.identify()<<"\n";return;}
      else if(action=="get"){in>>e>>fact;Pf p=dbs[e]->getProofFor(term(fact));if(p){std::cout<<"pf= n"<<id(p)<<"\n";proofs.push_back(p);}else std::cout<<"pf= null\n";return;}
      else if(action=="lazy-step"){size_t g;int closed,force;in>>e>>fact>>g>>closed>>force;if(auto* d=dynamic_cast<LazyCDProof*>(dbs[e].get()))d->addLazyStep(term(fact),generators[g].get(),TrustId::NONE,closed!=0,"fixture",force!=0);else if(auto* d=dynamic_cast<LazyCDProofChain*>(dbs[e].get())){if(closed){std::vector<Node>allowed;std::string s;while(in>>s)allowed.push_back(term(s));d->addLazyStep(term(fact),generators[g].get(),allowed,"fixture");}else d->addLazyStep(term(fact),generators[g].get());}else throw std::runtime_error("lazy database required");}
      else if(action=="lazy-state"){in>>e>>fact;if(auto* d=dynamic_cast<LazyCDProof*>(dbs[e].get()))std::cout<<"lazy= has:"<<tf(d->hasGenerator(term(fact)))<<" any:"<<tf(d->hasGenerators())<<"\n";else if(auto* d=dynamic_cast<LazyCDProofChain*>(dbs[e].get()))std::cout<<"chain= has:"<<tf(d->hasGenerator(term(fact)))<<" found:"<<tf(d->getGeneratorFor(term(fact))!=nullptr)<<"\n";else throw std::runtime_error("lazy database required");return;}
      else if(action=="links"){in>>e;auto* d=dynamic_cast<LazyCDProofChain*>(dbs[e].get());if(!d)throw std::runtime_error("chain required");auto links=d->getLinks();std::cout<<"links=";for(auto& link:links)std::cout<<" "<<link.first.getId()<<" :n"<<id(link.second);std::cout<<"\n";return;}
      else if(action=="expand"){in>>e>>fact;Pf p=dbs[e]->getProofFor(term(fact));if(p){std::vector<Node>free;expr::getFreeAssumptions(p.get(),free);std::cout<<"expanded= n"<<id(p)<<" "<<p->getRule()<<" "<<p->getResult().getId()<<" free:";for(auto& a:free)std::cout<<" "<<a.getId();std::cout<<"\n";}else std::cout<<"expanded= null\n";return;}
      else if(action=="step"){int ensure;size_t nc,na;in>>e>>fact>>rule>>ensure>>pol>>nc;std::vector<Node>c,a;std::string s;for(size_t i=0;i<nc;++i){in>>s;c.push_back(term(s));}in>>na;for(size_t i=0;i<na;++i){in>>s;a.push_back(term(s));}bool b=dbs[e]->addStep(term(fact),proofRuleOf(rule),c,a,ensure!=0,policy(pol));std::cout<<"db= added:"<<tf(b)<<"\n";return;}
      else if(action=="trusted"){int ensure;size_t nc,na;in>>e>>fact>>rule>>ensure>>pol>>nc;std::vector<Node>c,a;std::string s;for(size_t i=0;i<nc;++i){in>>s;c.push_back(term(s));}in>>na;for(size_t i=0;i<na;++i){in>>s;a.push_back(term(s));}std::cout<<"db= added:"<<tf(dbs[e]->addTrustedStep(term(fact),trustIdOf(rule),c,a,ensure!=0,policy(pol)))<<"\n";return;}
      else if(action=="rewrite"){int ensure;in>>e>>fact>>rule>>ensure>>pol;std::cout<<"db= added:"<<tf(dbs[e]->addTheoryRewriteStep(term(fact),rewriteRuleOf(rule),ensure!=0,policy(pol)))<<"\n";return;}
      else if(action=="lazy-trust"){in>>e>>fact>>rule;auto* d=dynamic_cast<LazyCDProof*>(dbs[e].get());if(!d)throw std::runtime_error("lazy proof required");d->addLazyStep(term(fact),nullptr,trustIdOf(rule));}
      else if(action=="proof"){size_t p;int copy;in>>e>>p>>pol>>copy;std::cout<<"db= added:"<<tf(dbs[e]->addProof(proofs[p],policy(pol),copy!=0))<<"\n";return;}
      else if(action=="buffer"){size_t b;int ensure;in>>e>>b>>ensure>>pol;std::cout<<"db= added:"<<tf(dbs[e]->addSteps(*buffers[b],ensure!=0,policy(pol)))<<"\n";return;}
      else throw std::runtime_error("database command");std::cout<<"-\n";return;
    }
    if(cmd=="PB") {
      if(action=="pinned-eager"||action=="probe-eager"){
        ensureEnv();size_t a,b;in>>a>>b;StatisticsRegistry stats;
        ProofChecker checker(stats,options::ProofCheckMode::NONE);
        for(auto r:{cvc5::ProofRule::TRUST,cvc5::ProofRule::SCOPE,cvc5::ProofRule::CONTRA})checker.registerChecker(r,&normal);
        ProofNodeManager manager(&nm,opts,&rr,&checker);
        auto member=envProofManager(EnvProofManager());auto* previous=dbEnv.get()->*member;dbEnv.get()->*member=&manager;
        bool consistent;
        if(action=="pinned-eager"){EagerProofGeneratorPinned g(*dbEnv,nullptr,"probe");auto t=g.mkTrustNodeTrusted(live[a],TrustId::THEORY_LEMMA,{live[b]},{},true);consistent=t.toProofNode()->getResult()==t.getProven();}
        else {EagerProofGenerator g(*dbEnv,nullptr,"probe");auto t=g.mkTrustNodeTrusted(live[a],TrustId::THEORY_LEMMA,{live[b]},{},true);auto p=t.toProofNode();auto contradiction=p->getChildren()[0];std::vector<Node>c;for(auto& child:contradiction->getChildren())c.push_back(child->getResult());theory::booleans::BoolProofRuleChecker real(&nm);consistent=p->getResult()==t.getProven() && real.check(cvc5::ProofRule::CONTRA,c,{})==contradiction->getResult();}
        dbEnv.get()->*member=previous;std::cout<<"eagerguard= consistent:"<<tf(consistent)<<"\n";return;
      }
      if(action=="probe-pop"){size_t i,j;in>>i>>j;ProofStepBuffer b(nullptr,true,true);b.addStep(cvc5::ProofRule::REFL,{},{},live[i]);b.popStep();bool added=b.addStep(cvc5::ProofRule::REFL,{},{},live[j]);std::cout<<"pbguard= readded:"<<tf(added)<<" steps:"<<b.getNumSteps()<<"\n";return;}
      if(action=="probe-bg"){ensureEnv();size_t i,j,k,l;in>>i>>j>>k>>l;cvc5::context::Context ctx;BufferedProofGenerator bg(*dbEnv,&ctx,false,true);bg.addStep(live[k],ProofStep(cvc5::ProofRule::TRANS,{live[i],live[j]},{}));Pf p=bg.getProofFor(live[l]);std::vector<Node> c;for(auto& q:p->getChildren())c.push_back(q->getResult());theory::uf::UfProofRuleChecker realChecker(&nm);Node checked=realChecker.check(p->getRule(),c,p->getArguments());std::cout<<"bgguard= rule:"<<p->getRule()<<" consistent:"<<tf(checked==p->getResult())<<"\n";return;}
      if(action=="pinned-pop"){size_t i,j;in>>i>>j;ProofStepBufferPinned b(nullptr,true,true);b.addStep(cvc5::ProofRule::REFL,{},{},live[i]);b.popStep();bool added=b.addStep(cvc5::ProofRule::REFL,{},{},live[j]);std::cout<<"pbguard= readded:"<<tf(added)<<" steps:"<<b.getNumSteps()<<"\n";return;}
      if(action=="pinned-bg"){ensureEnv();size_t i,j,k,l;in>>i>>j>>k>>l;cvc5::context::Context ctx;BufferedProofGeneratorPinned bg(*dbEnv,&ctx,false,true);bg.addStep(live[k],ProofStep(cvc5::ProofRule::TRANS,{live[i],live[j]},{}));Pf p=bg.getProofFor(live[l]);std::vector<Node> c;for(auto& q:p->getChildren())c.push_back(q->getResult());theory::uf::UfProofRuleChecker realChecker(&nm);Node checked=realChecker.check(p->getRule(),c,p->getArguments());std::cout<<"bgguard= rule:"<<p->getRule()<<" consistent:"<<tf(checked==p->getResult())<<"\n";return;}
      size_t b;std::string r,exp;
      if(action=="new"){int checker,unique,sym;in>>checker>>unique>>sym;buffers.push_back(std::make_unique<ProofStepBuffer>(checker?&pc:nullptr,unique!=0,sym!=0));}
      else if(action=="clear"){in>>b;buffers[b]->clear();}
      else if(action=="pop"){in>>b;buffers[b]->popStep();}
      else if(action=="copy"){size_t src;in>>b>>src;buffers[b]->addSteps(*buffers[src]);}
      else if(action=="state"){in>>b;auto& steps=buffers[b]->getSteps();std::cout<<"pb= size:"<<steps.size();for(auto& pair:steps){std::cout<<" "<<pair.first.getId()<<" "<<pair.second.d_rule<<" c:";for(auto& c:pair.second.d_children)std::cout<<" "<<c.getId();std::cout<<" a:";for(size_t i=0;i<pair.second.d_args.size();++i){std::cout<<" ";proofArgument(std::cout,pair.second.d_rule,i,pair.second.d_args[i]);}}std::cout<<"\n";return;}
      else if(action=="add"||action=="try"){size_t nc,na;in>>b>>r>>exp>>nc;std::vector<Node>c,a;std::string s;for(size_t i=0;i<nc;++i){in>>s;c.push_back(term(s));}in>>na;for(size_t i=0;i<na;++i){in>>s;a.push_back(term(s));}if(action=="add")std::cout<<"pb= added:"<<tf(buffers[b]->addStep(proofRuleOf(r),c,a,term(exp)))<<"\n";else{bool added=false;Node n=buffers[b]->tryStep(added,proofRuleOf(r),c,a,term(exp));std::cout<<"cv= "<<n.getId()<<" added:"<<tf(added)<<" p= "<<n<<"\n";live.push_back(n);}return;}
      else if(action=="trusted"){size_t nc,na;in>>b>>r>>exp>>nc;std::vector<Node>c,a;std::string s;for(size_t i=0;i<nc;++i){in>>s;c.push_back(term(s));}in>>na;for(size_t i=0;i<na;++i){in>>s;a.push_back(term(s));}std::cout<<"pb= added:"<<tf(buffers[b]->addTrustedStep(trustIdOf(r),c,a,term(exp)))<<"\n";return;}
      else throw std::runtime_error("buffer command");std::cout<<"-\n";return;
    }
    if(cmd=="PG") {
      ensureEnv();size_t g;std::string fact,rule,pol;
      if(action=="assumption")generators.push_back(std::make_unique<AssumptionProofGenerator>(&pnm));
      else if(action=="eager"){int bound;std::string name;in>>bound>>name;generators.push_back(std::make_unique<EagerProofGenerator>(*dbEnv,bound?&dbContext:nullptr,name));}
      else if(action=="trust-new"){std::string tid,s;size_t na;in>>tid>>na;std::vector<Node>a;while(in>>s)a.push_back(term(s));if(a.size()!=na)throw std::runtime_error("argument count");generators.push_back(std::make_unique<TrustProofGenerator>(*dbEnv,trustIdOf(tid),a));}
      else if(action=="eager-set"){size_t p;in>>g>>fact>>p;auto* e=dynamic_cast<EagerProofGenerator*>(generators[g].get());if(!e)throw std::runtime_error("eager generator required");e->setProofFor(term(fact),proofs[p]);}
      else if(action=="eager-node"||action=="eager-step"||action=="eager-trusted"||action=="eager-rewrite"||action=="eager-named"||action=="eager-propagate"||action=="eager-split"){
        in>>g>>fact;auto* e=dynamic_cast<EagerProofGenerator*>(generators[g].get());if(!e)throw std::runtime_error("eager generator required");TrustNode t;std::string a,b;int conflict;
        auto pf=[&](const std::string& s)->Pf{return s=="-"?nullptr:proofs[std::stoul(s)];};
        if(action=="eager-node"){in>>a>>conflict;t=e->mkTrustNode(term(fact),pf(a),conflict!=0);}
        else if(action=="eager-rewrite"){in>>a>>b;t=e->mkTrustedRewrite(term(fact),term(a),pf(b));}
        else if(action=="eager-named"){in>>a>>b;t=e->mkTrustNodeRewrite(term(fact),term(a),rewriteRuleOf(b));}
        else if(action=="eager-propagate"){in>>a>>b;t=e->mkTrustedPropagation(term(fact),term(a),pf(b));}
        else if(action=="eager-split")t=e->mkTrustNodeSplit(term(fact));
        else {std::string rule,s;size_t nc,na;in>>rule>>conflict>>nc;std::vector<Node>c,args;for(size_t i=0;i<nc;++i){in>>s;c.push_back(term(s));}in>>na;for(size_t i=0;i<na;++i){in>>s;args.push_back(term(s));}if(action=="eager-trusted")t=e->mkTrustNodeTrusted(term(fact),trustIdOf(rule),c,args,conflict!=0);else t=e->mkTrustNode(term(fact),proofRuleOf(rule),c,args,conflict!=0);}
        trusts.push_back(t);
      }
      else if(action=="table")generators.push_back(std::make_unique<TableGenerator>());
      else if(action=="conv"){int bound,ctx,ops;std::string pol,cpol,name;in>>bound>>pol>>cpol>>ctx>>ops>>name;
        generators.push_back(std::make_unique<TConvProofGenerator>(*dbEnv,bound?&dbContext:nullptr,pol=="ONCE"?TConvPolicy::ONCE:TConvPolicy::FIXPOINT,
          cpol=="STATIC"?TConvCachePolicy::STATIC:cpol=="DYNAMIC"?TConvCachePolicy::DYNAMIC:TConvCachePolicy::NEVER,name,ctx?&rtf:nullptr,ops!=0));}
      else if(action=="rw"||action=="has"||action=="rewriting"){
        in>>g;auto* c=dynamic_cast<TConvProofGenerator*>(generators[g].get());if(!c)throw std::runtime_error("conversion generator required");
        if(action=="rewriting"){in>>fact;Pf p=c->getProofForRewriting(term(fact));std::cout<<"pf= n"<<id(p)<<" conc "<<p->getResult().getId()<<"\n";proofs.push_back(p);live.push_back(p->getResult());return;}
        std::string t,kind;uint32_t tctx;int pre;
        if(action=="has"){in>>t>>tctx>>pre;Node r=c->getRewriteStep(term(t),tctx,pre!=0);std::cout<<"tc= has:"<<tf(c->hasRewriteStep(term(t),tctx,pre!=0))<<" step "<<(r.isNull()?std::string("null"):std::to_string(r.getId()))<<"\n";return;}
        std::string sv;in>>t>>sv>>pre>>tctx>>kind;Node a=term(t),b=term(sv);
        if(kind=="gen"){size_t k;in>>k;c->addRewriteStep(a,b,generators[k].get(),pre!=0,TrustId::NONE,false,tctx);}
        else if(kind=="trust"){std::string tid;in>>tid;c->addRewriteStep(a,b,nullptr,pre!=0,trustIdOf(tid),false,tctx);}
        else if(kind=="theory"){std::string r;in>>r;c->addTheoryRewriteStep(a,b,rewriteRuleOf(r),pre!=0,tctx);}
        else{std::string tid;in>>tid;std::vector<Node>args{mkTrustId(&nm,trustIdOf(tid)),a.eqNode(b)};
          if(kind=="rule")c->addRewriteStep(a,b,cvc5::ProofRule::TRUST,{},args,pre!=0,tctx);else c->addRewriteStep(a,b,ProofStep(cvc5::ProofRule::TRUST,{},args),pre!=0,tctx);}
      }
      else if(action=="seq"){std::string name;size_t k,x;in>>name>>k;std::vector<ProofGenerator*>ts;for(size_t j=0;j<k;++j){in>>x;ts.push_back(generators[x].get());}
        generators.push_back(std::make_unique<TConvSeqProofGenerator>(&pnm,ts,&dbContext,name));}
      else if(action=="seqreg"||action=="seqsub"||action=="seqtrust"){
        in>>g;auto* sq=dynamic_cast<TConvSeqProofGenerator*>(generators[g].get());if(!sq)throw std::runtime_error("sequence generator required");
        if(action=="seqreg"){std::string t,sv;size_t index;in>>t>>sv>>index;sq->registerConvertedTerm(term(t),term(sv),index);}
        else if(action=="seqsub"){size_t start,end;in>>fact>>start>>end;Pf p=sq->getSubsequenceProofFor(term(fact),start,end);if(!p){std::cout<<"pf= null\n";return;}std::cout<<"pf= n"<<id(p)<<"\n";proofs.push_back(p);return;}
        else{size_t k;std::string x;in>>k;std::vector<Node>cterms;for(size_t j=0;j<k;++j){in>>x;cterms.push_back(term(x));}trusts.push_back(sq->mkTrustRewriteSequence(cterms));}
      }
      else if(action=="set"||action=="unset"||action=="calls"){in>>g;auto* t=dynamic_cast<TableGenerator*>(generators[g].get());if(!t)throw std::runtime_error("table generator required");if(action=="calls"){std::cout<<"calls=";for(auto& n:t->calls)std::cout<<" "<<n.getId();std::cout<<"\n";return;}in>>fact;if(action=="set"){size_t p;in>>p;t->proofs[term(fact)]=proofs[p];}else t->proofs.erase(term(fact));}
      else if(action=="enabled"){int enabled;in>>enabled;opts.write_smt().produceProofs=enabled!=0;}
      else if(action=="closed"||action=="proof-closed"){std::string target,s;in>>target>>fact;std::vector<Node>allowed;while(in>>s)allowed.push_back(term(s));if(action=="closed")pfgEnsureClosedWrt(opts,term(fact),target=="-"?nullptr:generators[std::stoul(target)].get(),allowed,"fixture","fixture",false);else pfnEnsureClosedWrt(opts,proofs[std::stoul(target)].get(),allowed,"fixture","fixture");}
      else if(action=="buffered"){int unique,sym;in>>unique>>sym;generators.push_back(std::make_unique<BufferedProofGenerator>(*dbEnv,&dbContext,unique!=0,sym!=0));}
      else if(action=="state"){in>>g>>fact;std::cout<<"pg= has:"<<tf(generators[g]->hasProofFor(term(fact)))<<" name:"<<generators[g]->identify()<<"\n";return;}
      else if(action=="get"){in>>g>>fact;Pf p=generators[g]->getProofFor(term(fact));if(p){std::cout<<"pf= n"<<id(p)<<"\n";proofs.push_back(p);}else std::cout<<"pf= null\n";return;}
      else if(action=="to"){size_t db;int copy;in>>g>>fact>>db>>pol>>copy;std::cout<<"pg= added:"<<tf(generators[g]->addProofTo(term(fact),dbs[db].get(),policy(pol),copy!=0))<<"\n";return;}
      else if(action=="add"){size_t nc,na;in>>g>>fact>>rule>>pol>>nc;std::vector<Node>c,a;std::string s;for(size_t i=0;i<nc;++i){in>>s;c.push_back(term(s));}in>>na;for(size_t i=0;i<na;++i){in>>s;a.push_back(term(s));}auto* bg=static_cast<BufferedProofGenerator*>(generators[g].get());std::cout<<"pg= added:"<<tf(bg->addStep(term(fact),ProofStep(proofRuleOf(rule),c,a),policy(pol)))<<"\n";return;}
      else throw std::runtime_error("generator command");std::cout<<"-\n";return;
    }
    if(cmd=="PD"){
      size_t i,j;std::string k;in>>k;
      if(action=="uint"){uint32_t v;in>>v;bool b=ProofRuleChecker::getUInt32(term(k),v);std::cout<<"pd= "<<tf(b)<<" value:"<<v<<"\n";}
      else if(action=="trust"){TrustId id=TrustId::NONE;bool b=getTrustId(mkTrustId(&nm,trustIdOf(k)),id);std::cout<<"decode= "<<tf(b)<<" "<<id<<"\n";}
      else if(action=="rewrite"){cvc5::ProofRewriteRule id=cvc5::ProofRewriteRule::NONE;bool b=rewriter::getRewriteRule(rewriter::mkRewriteRuleNode(&nm,rewriteRuleOf(k)),id);std::cout<<"decode= "<<tf(b)<<" "<<id<<"\n";}
      else if(action=="bool"){int v;in>>v;bool val=v!=0;bool b=ProofRuleChecker::getBool(term(k),val);std::cout<<"pd= "<<tf(b)<<" value:"<<tf(val)<<"\n";}
      else if(action=="kind"){Node n=ProofRuleChecker::mkKindNode(&nm,(k=="LAST_KIND"?Kind::LAST_KIND:k=="NULL_EXPR"?Kind::NULL_EXPR:k=="UNDEFINED_KIND"?Kind::UNDEFINED_KIND:kindOf(k)));Kind v=Kind::NULL_EXPR;bool b=ProofRuleChecker::getKind(n,v);std::cout<<"pd= "<<tf(b)<<" kind:"<<kind::kindToString(v)<<"\n";}
      else if(action=="same"){in>>j;std::cout<<"pd= "<<tf(CDProof::isSame(term(k),live[j]))<<"\n";}
      else if(action=="symm"){Node n=CDProof::getSymmFact(term(k));std::cout<<"cv= "<<n.getId()<<" p= "<<n<<"\n";live.push_back(n);}
      else throw std::runtime_error("proof decoder command");return;
    }
    if(cmd=="PC"){
      std::string r;in>>r;
      if(action=="mode"){auto m=r=="NONE"?options::ProofCheckMode::NONE:r=="LAZY"?options::ProofCheckMode::LAZY:r=="EAGER"?options::ProofCheckMode::EAGER:options::ProofCheckMode::EAGER_SIMPLE;pc.setProofCheckMode(m);opts.write_proof().proofCheck=m;}
      else if(action=="reset")pc.reset();
      else if(action=="boolean")boolean.registerTo(&pc);
      else if(action=="uf")uf.registerTo(&pc);
      else if(action=="register"){std::string flavor;in>>flavor;ProofRuleChecker* c=flavor=="normal"?&normal:flavor=="fail"?&fail:nullptr;uint32_t level;if(in>>level)pc.registerTrustedChecker(proofRuleOf(r),c,level);else pc.registerChecker(proofRuleOf(r),c);}
      else if(action=="inspect"){auto rid=proofRuleOf(r);auto c=pc.getCheckerFor(rid);std::cout<<"pc= "<<(c==&normal?"normal":c==&fail?"fail":c==&boolean?"boolean":c==&uf?"uf":"none")<<" level:"<<pc.getPedanticLevel(rid)<<" pedantic:"<<tf(pc.isPedanticFailure(rid,nullptr))<<"\n";return;}
      else if(action=="debug"){std::string exp,s;size_t nc,na;in>>exp>>nc;std::vector<Node>c,a;for(size_t j=0;j<nc;++j){in>>s;c.push_back(term(s));}in>>na;for(size_t j=0;j<na;++j){in>>s;a.push_back(term(s));}Node n=pc.checkDebug(proofRuleOf(r),c,a,term(exp));std::cout<<"cv= "<<n.getId()<<" p= "<<n<<"\n";live.push_back(n);return;}
      else throw std::runtime_error("proof checker command");std::cout<<"-\n";return;
    }
    if(cmd=="PA"){
      size_t i,j;in>>i;
      if(action=="cong"){std::vector<Node>a;auto r=expr::getCongRule(live[i],a);std::cout<<"pa= "<<r;for(auto& n:a)std::cout<<" "<<n.getId();std::cout<<"\n";return;}
      Pf p=proofs[i];
      if(action=="free"){std::map<Node,std::vector<Pf>>m;expr::getFreeAssumptionsMap(p,m);std::cout<<"pa= free";for(auto& a:m){std::cout<<" "<<a.first.getId()<<" :";for(auto& pf:a.second)std::cout<<"n"<<id(pf)<<",";}std::cout<<"\n";}
      else if(action=="rules"){std::string r;std::unordered_set<cvc5::ProofRule>rs;while(in>>r)rs.insert(proofRuleOf(r));std::vector<Pf> ps;expr::getSubproofRules(p,rs,ps);std::cout<<"pa= rules";for(auto& pf:ps)std::cout<<" n"<<id(pf);std::cout<<"\n";}
      else if(action=="contains"){in>>j;std::cout<<"pa= "<<tf(expr::containsSubproof(p.get(),proofs[j].get()))<<"\n";}
      else if(action=="assumptions"){std::string s;std::unordered_set<Node> allowed;while(in>>s)allowed.insert(term(s));std::unordered_map<const ProofNode*,bool> cache;bool b=expr::containsAssumption(p.get(),cache,allowed);bool again=expr::containsAssumption(p.get(),cache,allowed);std::cout<<"pa= "<<tf(b)<<" again:"<<tf(again)<<" cached:"<<cache.size()<<"\n";}
      else if(action=="hash"){in>>j;ProofNodeHashFunction h;std::cout<<"pa= structural:"<<tf(h(p.get())==h(proofs[j].get()))<<" shared:"<<tf(h(p)==h(proofs[j]))<<"\n";}
      else throw std::runtime_error("proof algorithm command");return;
    }
    size_t i,j;std::string r,exp;Pf p;
    if(action=="assume"){in>>i;p=pnm.mkAssume(live[i]);}
    else if(action=="trusted"){std::string tid,s;size_t nc,na;in>>tid>>exp>>nc;std::vector<Pf>c;std::vector<Node>a;for(size_t j=0;j<nc;++j){in>>i;c.push_back(proofs[i]);}in>>na;for(size_t j=0;j<na;++j){in>>s;a.push_back(term(s));}p=pnm.mkTrustedNode(trustIdOf(tid),c,a,term(exp));}
    else if(action=="clone"){in>>i;p=proofs[i]->clone();}
    else if(action=="symm"){in>>i>>exp;p=pnm.mkSymm(proofs[i],term(exp));}
    else if(action=="cancel"){in>>i;ProofNode* q=ProofNodeManager::cancelDoubleSymm(proofs[i].get());std::vector<Pf>visit{proofs[i]};while(!visit.empty()){Pf c=visit.back();visit.pop_back();if(c.get()==q){p=c;break;}auto& cs=c->getChildren();visit.insert(visit.end(),cs.begin(),cs.end());}}
    else if(action=="node"){size_t nc,na;in>>r>>exp>>nc;std::vector<Pf>c;std::vector<Node>a;for(size_t j=0;j<nc;++j){in>>i;c.push_back(proofs[i]);}in>>na;for(size_t j=0;j<na;++j){in>>i;a.push_back(live[i]);}p=pnm.mkNode(proofRuleOf(r),c,a,term(exp));}
    else if(action=="trans"){in>>exp;std::vector<Pf>c;while(in>>i)c.push_back(proofs[i]);p=pnm.mkTrans(c,term(exp));}
    else if(action=="scope"){int ensure,minimize;in>>i>>ensure>>minimize>>exp;std::vector<Node>a;while(in>>j)a.push_back(live[j]);p=pnm.mkScope(proofs[i],a,ensure!=0,minimize!=0,term(exp));std::sort(a.begin(),a.end());std::cout<<"pf= scope-args";for(auto& n:a)std::cout<<" "<<n.getId();std::cout<<"\n";proofs.push_back(p);return;}
    else if(action=="copy"){in>>i>>j;std::cout<<"pf= updated:"<<tf(pnm.updateNode(proofs[i].get(),proofs[j].get()))<<"\n";return;}
    else if(action=="update-post"){
      in>>i>>j;
      ensureEnv();
      ReplacePost cb(proofs[j]);
      ProofNodeUpdater updater(*dbEnv,cb,true);
      updater.process(proofs[i]);
      describe(proofs[i]);
      return;
    }
    else if(action=="prop-post"){
      in>>i>>j;
      ensureEnv();
      auto* cnf=dynamic_cast<LazyCDProof*>(dbs[j].get());
      if(!cnf)throw std::runtime_error("expected a CNF proof database");
      prop::ProofPostprocess post(*dbEnv,cnf);
      const Pf& root=proofs[i];
      post.process(root);
      auto first=root->getChildren().at(0)->getRule();
      post.process(root);
      std::cout<<"propguard= "<<first<<" "<<root->getChildren().at(0)->getRule()<<"\n";
      return;
    }
    else if(action=="ensure"){in>>i;pnm.ensureChecked(proofs[i].get());std::cout<<"-\n";return;}
    else if(action=="info"){in>>i;describe(proofs[i]);return;}
    else throw std::runtime_error("proof command");
    if(!p)throw std::runtime_error("unexpected null proof");std::cout<<"pf= n"<<id(p)<<"\n";proofs.push_back(p);
  }
};
