static cvc5::ProofRule proofRuleOf(const std::string& s) {
  if(s=="ASSUME")return cvc5::ProofRule::ASSUME;
  if(s=="SCOPE")return cvc5::ProofRule::SCOPE;
  if(s=="MACRO_SR_PRED_INTRO")return cvc5::ProofRule::MACRO_SR_PRED_INTRO;
  if(s=="MACRO_SR_PRED_TRANSFORM")return cvc5::ProofRule::MACRO_SR_PRED_TRANSFORM;
  if(s=="REFL")return cvc5::ProofRule::REFL;
  if(s=="SYMM")return cvc5::ProofRule::SYMM;
  if(s=="TRANS")return cvc5::ProofRule::TRANS;
  if(s=="CONG")return cvc5::ProofRule::CONG;
  if(s=="NARY_CONG")return cvc5::ProofRule::NARY_CONG;
  if(s=="HO_CONG")return cvc5::ProofRule::HO_CONG;
  if(s=="PAIRWISE_CONG")return cvc5::ProofRule::PAIRWISE_CONG;
  if(s=="CONCAT_SPLIT")return cvc5::ProofRule::CONCAT_SPLIT;
  if(s=="CONCAT_CSPLIT")return cvc5::ProofRule::CONCAT_CSPLIT;
  if(s=="CONCAT_LPROP")return cvc5::ProofRule::CONCAT_LPROP;
  if(s=="CONCAT_CPROP")return cvc5::ProofRule::CONCAT_CPROP;
  throw std::runtime_error("unknown proof rule");
}
// Proof infrastructure fixtures/protocol; included by compare-nodes.cpp.
// The callbacks test framework dispatch, not production SMT proof rules.
class FrameworkRuleChecker : public ProofRuleChecker {
 public:
  FrameworkRuleChecker(NodeManager* nm,theory::Rewriter* rr,bool fail):ProofRuleChecker(nm),rr(rr),fail(fail){}
 protected:
  Node checkInternal(cvc5::ProofRule r,const std::vector<Node>& c,const std::vector<Node>& a) override {
    using PR=cvc5::ProofRule;NodeManager* nm=nodeManager();
    if(fail)return Node::null();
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
struct ProofCases {
  Options opts;ProofChecker pc;ProofNodeManager pnm;FrameworkRuleChecker normal,fail;
  std::vector<Pf> proofs;std::map<const ProofNode*,size_t> ids;
  NodeManager& nm;
  ProofCases(NodeManager& nm,theory::Rewriter& rr,StatisticsRegistry& sr):pc(sr,options::ProofCheckMode::NONE),pnm(&nm,opts,&rr,&pc),normal(&nm,&rr,false),fail(&nm,&rr,true),nm(nm){}
  static const char* tf(bool b){return b?"true":"false";}
  size_t id(const Pf& p){auto it=ids.find(p.get());if(it!=ids.end())return it->second;size_t i=ids.size();ids[p.get()]=i;return i;}
  void describe(const Pf& p){
    std::cout<<"pf= n"<<id(p)<<" "<<p->getRule()<<" "<<p->getResult().getId()<<" closed:"<<tf(p->isClosed())<<" children:";
    for(auto& c:p->getChildren())std::cout<<" n"<<id(c);
    std::vector<Node>a=p->getArguments();if(p->getRule()==cvc5::ProofRule::SCOPE)std::sort(a.begin(),a.end());
    std::cout<<" args:";for(auto& n:a)std::cout<<" "<<n.getId();std::cout<<"\n";
  }
  void op(const std::string& cmd,std::istringstream& in,std::vector<Node>& live){
    std::string action;in>>action;
    auto term=[&](const std::string& s){return s=="-"?Node::null():live[std::stoul(s)];};
    if(cmd=="PD"){
      size_t i,j;std::string k;in>>k;
      if(action=="uint"){uint32_t v;in>>v;bool b=ProofRuleChecker::getUInt32(term(k),v);std::cout<<"pd= "<<tf(b)<<" value:"<<v<<"\n";}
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
      else if(action=="register"){std::string flavor;in>>flavor;ProofRuleChecker* c=flavor=="normal"?&normal:flavor=="fail"?&fail:nullptr;uint32_t level;if(in>>level)pc.registerTrustedChecker(proofRuleOf(r),c,level);else pc.registerChecker(proofRuleOf(r),c);}
      else if(action=="inspect"){auto rid=proofRuleOf(r);auto c=pc.getCheckerFor(rid);std::cout<<"pc= "<<(c==&normal?"normal":c==&fail?"fail":"none")<<" level:"<<pc.getPedanticLevel(rid)<<" pedantic:"<<tf(pc.isPedanticFailure(rid,nullptr))<<"\n";return;}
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
    else if(action=="clone"){in>>i;p=proofs[i]->clone();}
    else if(action=="symm"){in>>i>>exp;p=pnm.mkSymm(proofs[i],term(exp));}
    else if(action=="cancel"){in>>i;ProofNode* q=ProofNodeManager::cancelDoubleSymm(proofs[i].get());std::vector<Pf>visit{proofs[i]};while(!visit.empty()){Pf c=visit.back();visit.pop_back();if(c.get()==q){p=c;break;}auto& cs=c->getChildren();visit.insert(visit.end(),cs.begin(),cs.end());}}
    else if(action=="node"){size_t nc,na;in>>r>>exp>>nc;std::vector<Pf>c;std::vector<Node>a;for(size_t j=0;j<nc;++j){in>>i;c.push_back(proofs[i]);}in>>na;for(size_t j=0;j<na;++j){in>>i;a.push_back(live[i]);}p=pnm.mkNode(proofRuleOf(r),c,a,term(exp));}
    else if(action=="trans"){in>>exp;std::vector<Pf>c;while(in>>i)c.push_back(proofs[i]);p=pnm.mkTrans(c,term(exp));}
    else if(action=="scope"){int ensure,minimize;in>>i>>ensure>>minimize>>exp;std::vector<Node>a;while(in>>j)a.push_back(live[j]);p=pnm.mkScope(proofs[i],a,ensure!=0,minimize!=0,term(exp));std::sort(a.begin(),a.end());std::cout<<"pf= scope-args";for(auto& n:a)std::cout<<" "<<n.getId();std::cout<<"\n";proofs.push_back(p);return;}
    else if(action=="copy"){in>>i>>j;std::cout<<"pf= updated:"<<tf(pnm.updateNode(proofs[i].get(),proofs[j].get()))<<"\n";return;}
    else if(action=="ensure"){in>>i;pnm.ensureChecked(proofs[i].get());std::cout<<"-\n";return;}
    else if(action=="info"){in>>i;describe(proofs[i]);return;}
    else throw std::runtime_error("proof command");
    if(!p)throw std::runtime_error("unexpected null proof");std::cout<<"pf= n"<<id(p)<<"\n";proofs.push_back(p);
  }
};
