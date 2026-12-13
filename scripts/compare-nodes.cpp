// The cvc5 side of scripts/compare-nodes: runs a script of node operations
// on cvc5's own NodeManager, linked from the reference build's objects, and
// prints the id of each node it makes. examples/compare_nodes.rs is eikon's
// side. Each line of the script is one operation:
//
//   SW empty sort; sequence element-sort i...; flatten i... construct words
//   SW chars i; nth i n       extract singleton words/elements; retain results
//   SW substr i start length|-; prefix|suffix i length; reverse i retain word
//   SW update i offset j; replace i j k retain updated word
//   SW split i j reverse initial-index retain remainder, print updated index
//   SW length|isempty|repeated i; find|rfind i j offset|-; overlap|roverlap i j
//   SW strncmp|rstrncmp i j n; hasprefix|hassuffix|bidirectional i j; hasoverlap i j rev
//   SU new r|-                  a SkolemCache, with or without the rewriter
//   SU cached k id a b|-        mkSkolemCached; push, possibly a's constant
//   SU typed k id a b|-         mkTypedSkolemCached, with a's type; push
//   SU fun k id a b|-           mkSkolemFun; push
//   SU fresh k name             mkSkolem; push
//   SU isskolem k i             isSkolem
//   SU index|length|reeq i      mkIndexVar, mkLengthVar, mkRegExpEqVar; push
//   SU and i...                 mkAnd; push
//   SU flatten kind i           flattenOp; print its nodes
//   SU prefix|suffix|suflen t n; unit i n (of i's type); push
//   SU component i; endpoint i rev     push, possibly null
//   SU decompose i              decomposeSubstrChain; print the base and both lists
//   SU empties i                collectEmptyEqs; print both results
//   SU like i; owner i          isConstantLike; print getOwnerStringType
//   SU repeat|loop i            getRepeatAmount; both bounds of a loop
//   SU forall bvl body; range t card; lenpos t       push
//   SU eager k t card           eagerReduce; push, possibly null
//   SU concat k rule x y rev; decomp k x l rev       push the conclusion, and
//                               print the new skolems
//   SU overlap c d rev          getSufficientNonEmptyOverlap
//   SU ext k a b                getExtensionalityConclusion; push
//   ST action i...              the string rewriter that RI strings makes and
//                               its StringsEntail, as follows
//   ST contains|infer a b       checkContains, inferEqsFromContains; push,
//                               possibly null, like all the results below
//   ST empty|homogeneous a      getStringOrEmpty, checkHomogeneousString; push
//   ST nonempty a; lengthone a  checkNonEmpty; checkLengthOne, both ways
//   ST multiset a b             checkMultisetSubset
//   ST list c i...              canConstantContainList
//   ST component ext|base rem|- dir n a... b...     componentContains(Ext) on
//                               the n components a... and on b...; print what
//                               is left of a..., the prefix and the suffix
//   ST strip dir strict|- n a... curr     stripSymbolicLength; push curr
//   ST endpoints dir n a... b...          stripConstantEndpoints
//   ST endpoints-pinned dir n a... b...   the same, as it is at the pin
//   ST substr i                 StringsEntail::rewriteViaMacroSubstrStripSymLength;
//                               push, and print the Rewrite and both outputs
//   ST eqext|lengthpreserve|indexofprefix i     rewriteEqualityExt,
//                               lengthPreserveRewrite, rewriteIndexofNormPrefix
//   ST suffix t n               mkSuffixFrom; push
//   ST match s r                firstMatch
//   ST stripendpoints i         rewriteViaMacroStrStripEndpoints; push
//   ST constelim i              rewriteViaMacroReInterUnionConstElim; push
//   ST indexofsym|indexofconst i ctn|-    rewriteViaMacroStrIndexofStripSymLength
//                               and ...StripConstPrefix; push
//   SR new                      a RegExpEntail without a rewriter
//   SR action engine i          engine is an index or r (temporary, with rewriter)
//   SR lower|upper engine i     getConstantBoundLengthForRegexp; push, possibly null
//   SR general engine i         getGeneralizedConstRegExp; push, possibly null
//   SR consume dir|- n i... j...  simpleRegexpConsume on the n strings i... and
//                               the regular expressions j...; print the result
//                               and what is left of both
//   SR const|epsilon|fixed i    isConstRegExp, hasEpsilonNode, and
//                               getFixedLengthForRegexp; push the last's result
//   SR nullable init i          isNullable, with the output parameter's old value
//   SR member s i               testConstStringInRegExp
//   SR includes i j             regExpIncludes, with the correction of
//                               "Regular expression inclusion in a star forgets
//                               the intersection case" (docs/cvc5-changes.md)
//   SR pinned i j               the same, as the pin has it
//   SR cached i j ...           the same as includes on the pairs i j, with one
//                               cache; print its size too
//   SE new rec|-; drop engine   manage no-rewriter ArithEntail caches
//   SE action engine i ...     engine is an index or temporary r0/r1 (rewriter)
//   SE arith|length|geq engine i normalize arithmetic/lengths/comparisons; push
//   SE approx|bound|lengthbound|pred engine i flag|- query; push, possibly null
//   SE predexp engine i initial simple|- predicate and explanation; push both
//   SE check engine a b strict|- simple|-; check0 engine a strict|- simple|-
//   SE simple|eq engine a [b]   simple nonnegative/equality checks
//   SE eqassume engine assumption a strict|-; assume engine assumption a b strict|-
//   SE assumptions engine a b strict|- assumption... check any assumption
//   SE zeros engine x y...    inferZerosInSumGeq; print kept/removed operands
//   SE safeguard engine i     isolated upstream safe-approximation crash
//   SA new|clear [s]       arithmetic substitutions
//   SA add|baseadd s v r  arithmetic or inherited generic insertion
//   SA apply s i flag|-   filtered substitution; retain result
//   SA baseapply s i      generic substitution; retain result
//   SA state s            dump ordered entries
//   SA traverse i flag|- shouldTraverse
//   SA has i target flag|- hasArithSubterm
//   SA context i flag|- value index  initial/child/operator context values
//   SS new|drop|clear [s]  manage ordered substitution objects
//   SS add s v r|-        add mapping or fresh skolem; null adds explicit null
//   SS fresh s i...       fresh skolems for a vector; pairs s v r... adds pairs
//   SS eq s i             addEquality
//   SS append|range|rrange s t append/apply/reverse-apply, including self aliases
//   SS state|map|print s  dump ordered entries/map/printed representation
//   SS contains|get|find|apply|reverse s i  query or apply; retain node results
//   SS equality s i      getEquality by entry index; retain
//   SM new 0|1            a SubstitutionMap on its own context or on the
//                         shared one; SM push|pop push or pop the shared one
//   SM add m x t inv      addSubstitution(x, t, inv); SM merge m src inv
//                         addSubstitutions(src, inv)
//   SM state|subs|has m [x]  entries in order, getSubstitutions by id,
//                         hasSubstitution
//   SM get|apply|formula m [x [rw]]  getSubstitution, apply (rewriting if
//                         rw), toFormula; retain
//   AC pred K               associativity/idempotence predicates
//   AC norm i               cached ACI normal form; push
//   AC same a b             isACINorm
//   AC identity|zero K type neutral/absorbing element; push, possibly null
//   AC absorb i             isAbsorb with its operator's actual zero element
//   RI arith                 enable arithmetic, UF, BV, Boolean and builtin rewriting
//   RI strings               all of these and those of strings
//   RI arrays                all of these and the array rewriter
//   RI sets                  all of these and safe set rewriting (card/rels off)
//   RI datatypes             all of these and datatype rewriting
//   QA set attr i j...       setUserAttribute on i with node values j...
//   QA sygus i flag; side i j; id i number   mark internal annotations
//   QA compute|accum i       compute fresh / accumulate QAttributes; print fields
//   QA clear; reset          clear accumulated fields / cached QuantAttributes
//   QA cache|query i         compute / query the cache, including printed names
//   QA check|annotation i    checkSygusConjecture/hasPattern or its annotation
//   QA attr preserve|elim; named K bvl body name; bounded bvl body   push result
//   QA setlevel i level; level i initial   set / get instantiation level
//   QP new i|- [eq]; drop p  construct / destroy QuantPhaseReq
//   QP init p i eq           initialize, retaining prior requirements as cvc5 does
//   QP state p; query p i    print ordered maps / query a literal's required phase
//   QP polarity|entail i child hasPol pol    get[Entail]Polarity, both outputs
//   QO key value            quantifier option (reset, or one safe variation)
//   QW info i; safe i j      literal/closure/standard and capture-safety checks
//   RQ p|q i                 quantifier pre/post response; do not push
//   QS i index               split one datatype variable of quantifier i; push
//   BV new; variable engine sort    default inverter / cached solve variable (push)
//   BV path engine lit pv initial...   append the reversed path (push rebuilt literal)
//   BV solve engine pv lit          consume the stored path without a query (push)
//   BV invert lit pv                Boolean helper, CONCAT excluded (push)
//   BI mode pol litkind index x s t parent   BV invertibility condition; push
//                            positive equality only; mult/urem/udiv/and/or/lshr/ashr/shl/sext
//   RD p|q i                 datatype pre/post response; do not push
//   DP name sort             create a parametric List(T) and its instance; append both types
//   DH options flag          update dt-share-sel
//   DH normalize|expand|updater i     datatype helpers; push result or null
//   DH selector i share      expandApplySelector; push
//   DH projection i indices...       TupleUtils::getTupleProjection; push
//   DH project-op indices...         ProjectOp constant; push
//   RT p|q i                 set pre/post response; do not push
//   SN normal|elements i     constant-normal-form predicate or sorted elements
//   SN from sort n|t i...    elementsToSet using Nodes or TNodes; push
//   SN empty sort            empty set; push
//   SN bop kind sort start|- i...    right-associated mkBop; push
//   SN characteristic i count      getCharacteristicSet; push
//   SN equality|membership i       direct set rewriter helpers; push
//   AW sort i                constant array of sort, with default live[i]; push
//   RZ p|q i                 array pre/post response; do not push
//   HM new                   a ResourceManager with its own Options, registry of
//                            statistics, listener and other statistics; m below
//   HM limits m c p          set the cumulative and the per-call resource limit
//   HM begin|refresh m       beginCall, refresh
//   HM enable m t|f          setEnabled
//   HM spend m R n; infer m I n      spend a Resource or an InferenceId n times
//   HM terminator m k|-      a terminator that says yes from its k-th poll on
//   HM parent m j|-          setParent
//   HM check m n             terminationRequested, n times
//   HM close m               destroy the manager and keep its statistics
//   HM average|number|kind|count m x     add to the other statistics
//   HM flags m t|f t|f       print internal, print all statistics
//   HM snapshot|diff m       storeSnapshot, printDiff
//                            all print the state and the statistics of m
//   HS                       print the statistics: the rewriter's steps and,
//                            with RI strings, how often each Rewrite applied
//   RA|RS p|q i              arithmetic/strings pre/post response, without
//                            retaining it
//   AX eq|bv i               extended equality / inequality-to-BV rewriting; push
//   AF can|flat|collect i K... flatten predicate, ordered leaves/coefficient pairs
//   AF node i K...           flatten node constructor; push
//   AR eval|reflexive K a b   tryEvaluateRelation[Reflexive]
//   AR build K a b negate    buildRelation; push
//   AR integer|real s K      build an inequality from a copy of Sum; push
//   AR normalize i flag|-   normalizeEquality with optional sign output; push
//   AR decompose s follow init  decomposeSum with sign output; push both
//   AR decompose-default s  decomposeSum overload without sign; push both
//   AR decompose-rel a b    decomposeRelation; push both
//   AA new|clear [s]     create/clear an arithmetic Sum
//   AA add|nomixed s i negate  accumulate a term; dump keys and coefficients
//   AA monomial s i c   accumulate monomial and dump the mutated coefficient
//   AA integral|print s test integrality/print the Sum
//   AA collect s        collectSum; push
//   AA distribute i... distributeMultiplication; push
//   AN atom i            isAtom
//   AN bool|int value    arithmetic mkConst overloads; push
//   AN rational|ran i    mkConst from a Rational/RAN wrapper; push
//   AN zero i...|zeron i getZeroChild of a vector/node; push null or first zero
//   AN nonlinear i...   mkNonlinearMult; push
//   AN mult|multran c m  mkMultTerm Rational/RAN overload; push
//   AN multvec c i...   mkMultTerm with sorted factors; push
//   AN remove|ensure i  removeToReal/ensureReal; push
//   AN maybe type i     maybeEnsureReal; push
//   AO leaf|term i j     LeafNodeComparator or TermComparator
//   AO sortleaf|sortterm i... sort a vector by that comparator; dump its ids
//   AS new|clear [m]      create or clear a monomial sum
//   AS mono|sum|lit m i   add a term/sum/literal, dump status and map ids
//   AS split i c v       getMonomial with initial outputs c,v
//   AS isolate m v k c r isolate with initial coefficient c (null) and side r; push both
//   AS decompose i v - c r decompose with initial outputs c,r; push both
//   AS literal m v k doCoeff init isolate as a literal; push it
//   AS mixed m v EQUAL doCoeff init documented mixed-equality rejection; no node output
//   AS build m           mkNode; push it
//   AS coeff c|- v       mkCoeffTerm with null or constant coefficient; push
//   AS cast i            castToReal; push
//   AS solve i v         solveEqualityFor; push (possibly null)
//   PN make <i>          mkPolyNorm(live[i]); push a polynomial
//   PN raw|get <i>       mkPolyNorm(...).toNode(type) or getPolyNorm; push node
//   PN node <p> <sort>   polynomial p.toNode(sort); push node
//   PN equal|rel <i> <j> isArithPolyNorm or isArithPolyNormRel, with coefficients
//   PN premise <i> <j>   relation premise if rel succeeds, else null; push node
//   PN check <p> <q>     empty, isEqual, isConstant and isEqualMod
//   PN add|sub|mul <p> <q> mutate p using a copy of polynomial q
//   PN mono <p> <i|-> <c> <neg> addMonomial (null for -)
//   PN multmono <p> <i|-> <c> multiplyMonomial (null for -)
//   PN scale|mod <p> <c> mulCoeffs or modCoeffs
//   PN clear <p>         clear polynomial p
//   S <name> <sort>       mkDummySkolem(name, sort); push it
//   B <name> <sort>       mkBoundVar(name, sort); push it
//   C <0|1>               mkConst(bool); push it
//   Z <int>               mkConstInt(Rational(int)); push it
//   Q <num> <den>         mkConstReal(Rational(num, den)); push it
//   A <c>,<c>,...|-       mkConst(String) of those code points (- for
//                         none); push it
//   U <KIND> <a> [<b>]    mkConst of the operator of a parameterized
//                         KIND (REGEXP_REPEAT, REGEXP_LOOP,
//                         BITVECTOR_EXTRACT, ...) with indices a and b, or
//                         for CONST_BITVECTOR the bit-vector of width a and
//                         arbitrary-precision decimal value b; push it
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
//   R <i> <lang> <dag> <depth> <abcd>
//                         live[i] and its type (getType()), printed to a
//                         std::stringstream whose output language is lang
//                         (smt2, sygus or ast), whose --dag-thresh and
//                         --expr-depth are dag and depth, and whose four
//                         flags are a (print-arith-lit-token), b
//                         (print-skolem-definitions), c
//                         (bv-print-consts-as-indexed-symbols) and d
//                         (flatten-ho-chains), each 0 or 1: "p= <node> ::
//                         <type>", a newline written as \n
//   RM <lang> <dag> <depth> <abcd> <u> <ns> <sort>... <nt> <term>...
//                         an smt::Model(true, ""), printed (<<) to a
//                         std::stringstream with the settings of R and the
//                         --model-u-print u (none, decl-sort-and-fun,
//                         decl-fun or dt): "m= <model>". Each of its ns sorts
//                         is <s> <ne> <i>..., addDeclarationSort(s, {live[i],
//                         ...}), and each of its nt terms <i> <j>,
//                         addDeclarationTerm(live[i], live[j])
//   RC <lang> <dag> <depth> <abcd> n <k> <i>...
//   RC <lang> <dag> <depth> <abcd> s <k> <name>...
//                         an UnsatCore of the k nodes live[i] or of the k
//                         names ("" for the empty name), printed (<<) to a
//                         std::stringstream with the settings of R:
//                         "u= <core>"
//   GR <nv> <v>... <nn> <n>... <rec> <ns> <spec>...
//                         a SygusGrammar of the sygus variables live[v] and
//                         the non-terminals live[n], to which each spec adds:
//                         <k> r <i> addRule(nts[k], live[i]), <k> c
//                         addAnyConstant(nts[k], its type) or <k> v
//                         addAnyVariable(nts[k]); then its toString(), and
//                         resolve(). Prints the ids of the sygus datatypes
//                         that the start symbol's reaches, in the order in
//                         which the constructors' arguments first name them,
//                         which are D<m> from then on, and "g= <toString> |
//                         <rec>", where <rec> is "-" or, if rec is 1, the
//                         toString() of the grammar that
//                         SygusGrammar(vars, datatype) reconstructs
//   SB <i> <0|1>          sygusToBuiltin(live[i], isExternal); push it
//   SZ <i>                getSygusTermSize(live[i]), as sz=<n>
//   UV <s> <k>            mkConst(UninterpretedSortValue(s, Integer(k))) of
//                         the uninterpreted sort s; push it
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
//   EV <alpha> <i> <n> <arg> <val>... [<key> <val>...]
//                         Evaluator(nullptr, alpha), n substitution pairs and
//                         the remaining pairs a visited map; prints result id
//                         and text, or null, without pushing it
//   GP <kind>             GenericOp(kind), pushed
//   GO <kind> <i>...      getOperatorForIndices, pushed (possibly null)
//   GI <kind> <i>         getIndicesForOperator, prints indices' ids
//   GC <i>                getConcreteApp(live[i]), pushed
//
//   RI [uf|bv|arith]            initialize Boolean/builtin (optionally UF, or UF/BV); other
//                         theories use builtin's identity cases on both sides
//   RW <i>                rewrite, push and print result id and text
//   RX <a|n> <i>          extendedRewrite, aggressive or not; push
//   RXP <a|n> <i>         the same with extended_rewrite.cpp as it is at the
//                         pin (here only; see CORRECTED in compare-nodes)
//   RB <p|q> <i>          Boolean pre/postRewrite; print id, status and text
//   RU <p|q> <i>          UF pre/postRewrite
//   RV <p|q> <i>          BV pre/postRewrite, including response status
//   BE <e|s> <i>          BV expandDefinition or static eliminateOverflows; push
//   BA <rule> <i>         BV rule applies (no node retained)
//   BR <rule> <check> <i> BV rule run, with/without applicability check
//   BC <rule> <kind> <i>  BV ApplyRuleToChildren, kind AND/CONCAT
//   BL <i>               BV LinearRewriteStrategy with 20 core/eval slots
//   BN <i>                Boolean NNF normalization; retain result
//   UR <d|b|v|a|s|x|t|c|r> <rule> <i>    named rule, directly (UF/Boolean/BV) or via core; retain result
//   RF <d|b|v|a|s|x|t|c|r> <ctx> <a> <b> find named rule, directly (UF/Boolean/BV) or via core
//   TU kind <kind>        TermUtil's predicates on kinds
//   TU info|theory <i>    its predicates on a term; Theory::theoryOf, isLeafOf
//   TU contains <q> <i>   computeInstConstContainsForQuant
//   TU variable <q> <i>   getVariableNum
//   TU value|max|const <sort> [v]  mkTypeValue, mkTypeMaxValue, mkTypeConst; push
//   TU instconst <q> <sort>  a fresh instantiation constant of q; push
//   TU simple|negate|ensure|remove|inst <i> [kind|sort]  simpleNegate,
//                         mkNegate, ensureType, getRemoveQuantifiers,
//                         getInstConstAttr; push
//   EVR ...               EV with the configured rewriter
//   EVP ...               EV, by the evaluator as the pin has it
//   NC <i>                identity NodeConverter, pushed
//   CS <i>                SubtypeElimNodeConverter, pushed
//   SH <i>                ElimShadowNodeConverter::eliminateShadow, pushed
//   NT <i>                identity convertType of live[i]'s type; print its id
//
// F, L, P and I print the name of the skolem (its VarNameAttr) after its id.
//
// The operations whose name begins with c use context-dependent objects of
// src/context, which hold nodes: a CDO<Node> (o), CDList<Node> (l),
// CDHashMap<Node, Node> (m), CDHashSet<Node> (h), CDInsertHashMap<Node,
// Node> (n) and CDQueue<Node> (q), each made with new (true). Those whose
// name begins with k do the same on objects of trackers (Tracker, below),
// where an argument <i> is the tracker Tracker(i), made for the operation,
// instead of live[i]; a tracker counts its copies as a node counts its
// references. After what a c or k operation prints come the ids of the
// trackers whose count reached 0 meanwhile, in order, as #<id>.
//
//   cP                    push the context; prints l=<level>
//   cQ                    pop the context; prints l=<level>
//   cO <x> [<i>]          make an object of kind x (o, l, m, h, n or q); a
//                         CDO with <i> is CDO(context, live[i])
//   cX <x> <k>            destroy the k-th object of kind x (deleteSelf;
//                         the last takes its place). A hash container is
//                         destroyed at level 0 only, and its keys and values
//                         are kept (in its order of insertion) while it is,
//                         and then dropped from the back, so that the order
//                         in which its hash table destroys them (which
//                         eikon's does not share, docs/porting.md) frees no
//                         node
//   cs <k> <i>            o[k].set(live[i])
//   cg <k>                o[k].get(): its id, or null
//   ca <k> <i>            l[k].push_back(live[i])
//   ci <k> <i> <j>        m[k].insert(live[i], live[j]): t or f
//   cb <k> <i> <j>        m[k][live[i]] = live[j]
//   cf <k> <i>            m[k].find(live[i]): the id of its data, or end
//   cc <k>                m[k].clear(), at level 0 only, its keys and values
//                         kept as for cX
//   cj <k> <i>            h[k].insert(live[i]): t or f
//   ck <k> <i>            h[k].contains(live[i]): t or f
//   cu <k> <i> <j>        n[k].insert_safe(live[i], live[j]): t or f
//   cw <k> <i>            n[k][live[i]] if n[k].contains(live[i]): its id,
//                         or no
//   cz <k> <i>            q[k].push(live[i])
//   cx <k>                q[k].pop(), or empty if it is
//   cr <x> <k>            the contents of the k-th object of kind x (l, m,
//                         h, n or q): n=<size>, then the ids of its elements
//                         in order (a list's or queue's from begin(), a
//                         map's keys and data in order of insertion, a set's
//                         or insert-only map's in the order of key_begin())
//   kO, kX, ks, ...       the same on the objects of trackers

#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

#include "context/cdhashmap.h"
#include "context/cdhashset.h"
#include "context/cdinsert_hashmap.h"
#include "context/cdlist.h"
#include "context/cdo.h"
#include "context/cdqueue.h"
#include "context/context.h"
#include "expr/dtype.h"
#include "expr/dtype_cons.h"
#include "expr/node.h"
#include "expr/node_manager.h"
#include "expr/node_manager_attributes.h"
#include "expr/skolem_manager.h"
#include "expr/sygus_grammar.h"
#include "expr/type_node.h"
#include "options/io_utils.h"
#include "options/language.h"
#include "options/printer_options.h"
#include "options/smt_options.h"
#include "proof/unsat_core.h"
#include "proof/proof.h"
#include "proof/proof_step_buffer.h"
#include "proof/proof_generator.h"
#include "proof/buffered_proof_generator.h"
#include "proof/assumption_proof_generator.h"
#include "proof/lazy_proof.h"
#include "proof/lazy_proof_chain.h"
#include "proof/proof_ensure_closed.h"
#include "proof/eager_proof_generator.h"
#include "proof/trust_node.h"
#include "proof/trust_proof_generator.h"
#include "rewriter/rewrites.h"
#include "theory/uf/proof_checker.h"
#include "theory/booleans/proof_checker.h"
#include "proof/proof_node.h"
#include "proof/proof_node_algorithm.h"
#include "proof/proof_node_manager.h"
#include "proof/proof_node_updater.h"
#include "prop/proof_post_processor.h"
#include "proof/proof_checker.h"
#include "proof/proof_rule_checker.h"

#include "proof/conv_proof_generator.h"
#include "proof/conv_seq_proof_generator.h"
#include "smt/model.h"
#include "theory/datatypes/sygus_datatype_utils.h"
#include "theory/type_enumerator.h"
#include "theory/evaluator.h"
#include "theory/arith/arith_poly_norm.h"
#include "theory/arith/arith_msum.h"
#include "theory/arith/rewriter/ordering.h"
#include "theory/arith/rewriter/node_utils.h"
#include "theory/arith/rewriter/addition.h"
#include "expr/algorithm/flatten.h"
#include "expr/aci_norm.h"
#include "expr/subs.h"
#include "theory/substitutions.h"
#include "theory/arith/arith_subs.h"
#include "smt/env.h"
#include "theory/arith/operator_elim.h"
#include "theory/arith/arith_rewriter.h"
#include "theory/arrays/theory_arrays_rewriter.h"
#include "theory/sets/theory_sets_rewriter.h"
#include "theory/datatypes/datatypes_rewriter.h"
#include "options/datatypes_options.h"
#include "theory/datatypes/tuple_utils.h"
#include "theory/datatypes/project_op.h"
#include "theory/sets/normal_form.h"
#include "expr/array_store_all.h"
// Compile the pinned definition here so its variadic helper templates are
// visible for direct tests as well as the rewriter methods.
#include "theory/arith/arith_rewriter.cpp"
#include "theory/strings/arith_entail.h"
#include "theory/strings/word.h"
#include "expr/sequence.h"
#include "theory/arith/rewriter/rewrite_atom.h"
#include "theory/arith/arith_utilities.h"
#include "theory/quantifiers/term_util.h"
#include "theory/quantifiers/quantifiers_attributes.h"
#include "theory/quantifiers/quant_util.h"
#include "theory/quantifiers/bv_inverter_utils.h"
#include "theory/quantifiers/bv_inverter.h"
#include "theory/quantifiers/quant_split.h"
#include "theory/quantifiers/quantifiers_rewriter.h"
#include "theory/quantifiers/fmf/bounded_integers.h"
#include "theory/rewriter.h"
#include "theory/bv/theory_bv_rewrite_rules.h"
#include "theory/bv/theory_bv_rewriter.h"
#include "theory/bv/theory_bv_rewrite_rules_core.h"
#include "theory/bv/theory_bv_rewrite_rules_normalization.h"
#include "theory/bv/theory_bv_rewrite_rules_simplification.h"
#include "theory/bv/theory_bv_rewrite_rules_operator_elimination.h"
#include "theory/bv/theory_bv_rewrite_rules_constant_evaluation.h"
#include "theory/booleans/theory_bool_rewriter.h"
#include "theory/builtin/theory_builtin_rewriter.h"
#include "theory/uf/theory_uf_rewriter.h"
#include "expr/node_converter.h"
#include "expr/elim_shadow_converter.h"
#include "expr/subtype_elim_node_converter.h"
#include "theory/builtin/generic_op.h"
#include "util/cardinality.h"
#include "util/bitvector.h"
#include "util/cardinality_class.h"
#include "util/rational.h"
#include "util/regexp.h"
#include "util/string.h"
#include "util/uninterpreted_sort_value.h"
#include "theory/strings/skolem_cache.h"
#include "theory/strings/strings_entail.h"
#include "theory/strings/strings_rewriter.h"
#include "theory/strings/theory_strings_utils.h"
// compare-nodes links cvc5's regexp_entail.cpp, strings_entail.cpp,
// evaluator.cpp, arith_msum.cpp and extended_rewrite.cpp twice: with one correction each under their own
// names, which is what everything else calls, and as they are under these.
#include "theory/strings/regexp_entail.h"
#undef CVC5__THEORY__STRINGS__REGEXP_ENTAIL_H
#define RegExpEntail RegExpEntailPinned
#include "theory/strings/regexp_entail.h"
#undef RegExpEntail
#undef CVC5__THEORY__STRINGS__STRING_ENTAIL_H
#define StringsEntail StringsEntailPinned
#include "theory/strings/strings_entail.h"
#undef StringsEntail
#include "theory/evaluator.h"
#undef CVC5__THEORY__EVALUATOR_H
#define Evaluator EvaluatorPinned
#define EvalResult EvalResultPinned
#include "theory/evaluator.h"
#undef Evaluator
#undef EvalResult
#include "theory/arith/arith_msum.h"
#undef CVC5__THEORY__ARITH__MSUM_H
#define ArithMSum ArithMSumPinned
#include "theory/arith/arith_msum.h"
#undef ArithMSum
#include "theory/quantifiers/extended_rewrite.h"
#undef CVC5__THEORY__QUANTIFIERS__EXTENDED_REWRITE_H
#define ExtendedRewriter ExtendedRewriterPinned
#include "theory/quantifiers/extended_rewrite.h"
#undef ExtendedRewriter

#undef CVC5__PROOF__PROOF_STEP_BUFFER_H
#define ProofStep ProofStepPinned
#define ProofStepBuffer ProofStepBufferPinned
#include "proof/proof_step_buffer.h"
#undef ProofStep
#undef ProofStepBuffer
#undef CVC5__PROOF__BUFFERED_PROOF_GENERATOR_H
#define BufferedProofGenerator BufferedProofGeneratorPinned
#include "proof/buffered_proof_generator.h"
#undef BufferedProofGenerator
#undef CVC5__PROOF__EAGER_PROOF_GENERATOR_H
#define EagerProofGenerator EagerProofGeneratorPinned
#include "proof/eager_proof_generator.h"
#undef EagerProofGenerator

#include "base/listener.h"
#include "options/base_options.h"
#include "options/options.h"
#include "theory/inference_id.h"
#include "theory/strings/sequences_stats.h"
#include "util/resource_manager.h"
#include "util/statistics_registry.h"
#include "util/statistics_stats.h"

using namespace cvc5::internal;

// Rewriter::d_resourceManager, which is private and which Env sets as a
// friend: an explicit instantiation may name it.
struct RewriterResourceManager
{
  using Member = ResourceManager* theory::Rewriter::*;
};
RewriterResourceManager::Member resourceManagerOf(RewriterResourceManager);
template <RewriterResourceManager::Member M>
struct MemberAccess
{
  friend RewriterResourceManager::Member resourceManagerOf(
      RewriterResourceManager)
  {
    return M;
  }
};
template struct MemberAccess<&theory::Rewriter::d_resourceManager>;

// the datatypes declared so far (D<m>)
static std::vector<TypeNode> datatypes;

// the named uninterpreted sorts made so far (N<k>), by k
static std::map<size_t, TypeNode> usorts;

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
      // A:index:element also permits a multi-character index sort.
      size_t sep = s[1] == ':' ? s.find(':',2) : std::string::npos;
      std::string isort = sep == std::string::npos ? s.substr(1,1) : s.substr(2,sep-2);
      std::string esort = sep == std::string::npos ? s.substr(2) : s.substr(sep+1);
      // in order, as eikon makes them
      TypeNode index = sortOf(nm, isort);
      TypeNode elem = sortOf(nm, esort);
      return NodeManager::mkArrayType(index, elem);
    }
    case 'P':
    {
      TypeNode first = sortOf(nm, s.substr(1, 1));
      TypeNode second = sortOf(nm, s.substr(2));
      return nm.mkTupleType({first, second});
    }
    case 'D': return datatypes[std::stoul(s.substr(1))];
    case 'N':
    {
      // the uninterpreted sort u<k>, made on first use
      size_t k = std::stoul(s.substr(1));
      auto it = usorts.find(k);
      if (it == usorts.end())
      {
        it = usorts.emplace(k, nm.mkSort("u" + std::to_string(k))).first;
      }
      return it->second;
    }
    case 'G': return nm.stringType();
    case 'Q': return nm.mkSequenceType(sortOf(nm,s.substr(1)));
    case 'E': return nm.regExpType();
    case 'Z': return nm.mkSetType(sortOf(nm,s.substr(1)));
    case 'F':
    {
      // F, then the sorts of the arguments and of the range, a letter each
      std::vector<TypeNode> args;
      for (size_t i = 1; i + 1 < s.size(); ++i)
      {
        args.push_back(sortOf(nm, s.substr(i, 1)));
      }
      TypeNode range = sortOf(nm, s.substr(s.size() - 1));
      return nm.mkFunctionType(args, range);
    }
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

// Reads <lang> <dag> <depth> <abcd> and applies them to ss, as R describes.
static void applySettings(std::istream& in, std::stringstream& ss)
{
  std::string lang, fl;
  int64_t dag, depth;
  in >> lang >> dag >> depth >> fl;
  options::ioutils::applyOutputLanguage(
      ss,
      lang == "ast"     ? Language::LANG_AST
      : lang == "sygus" ? Language::LANG_SYGUS_V2
                        : Language::LANG_SMTLIB_V2_6);
  options::ioutils::applyDagThresh(ss, dag);
  options::ioutils::applyNodeDepth(ss, depth);
  options::ioutils::applyPrintArithLitToken(ss, fl[0] == '1');
  options::ioutils::applyPrintSkolemDefinitions(ss, fl[1] == '1');
  options::ioutils::applyBvPrintConstsAsIndexedSymbols(ss, fl[2] == '1');
  options::ioutils::applyFlattenHOChains(ss, fl[3] == '1');
}

// text with each newline written as \n
static std::string escaped(const std::string& text)
{
  std::string esc;
  for (char c : text)
  {
    esc += (c == '\n' ? std::string("\\n") : std::string(1, c));
  }
  return esc;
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
      {"BITVECTOR_ULTBV", Kind::BITVECTOR_ULTBV},
      {"BITVECTOR_COMP", Kind::BITVECTOR_COMP},
      {"BITVECTOR_SLTBV", Kind::BITVECTOR_SLTBV},
      {"BITVECTOR_ITE", Kind::BITVECTOR_ITE},
      {"BITVECTOR_EAGER_ATOM", Kind::BITVECTOR_EAGER_ATOM},
      {"BITVECTOR_NAND", Kind::BITVECTOR_NAND},
      {"BITVECTOR_NOR", Kind::BITVECTOR_NOR},
      {"BITVECTOR_XNOR", Kind::BITVECTOR_XNOR},
      {"BITVECTOR_SDIV", Kind::BITVECTOR_SDIV},
      {"BITVECTOR_SREM", Kind::BITVECTOR_SREM},
      {"BITVECTOR_SMOD", Kind::BITVECTOR_SMOD},
      {"BITVECTOR_REDAND", Kind::BITVECTOR_REDAND},
      {"BITVECTOR_NEGO", Kind::BITVECTOR_NEGO},
      {"BITVECTOR_UADDO", Kind::BITVECTOR_UADDO},
      {"BITVECTOR_SADDO", Kind::BITVECTOR_SADDO},
      {"BITVECTOR_UMULO", Kind::BITVECTOR_UMULO},
      {"BITVECTOR_SMULO", Kind::BITVECTOR_SMULO},
      {"BITVECTOR_USUBO", Kind::BITVECTOR_USUBO},
      {"BITVECTOR_SSUBO", Kind::BITVECTOR_SSUBO},
      {"BITVECTOR_SDIVO", Kind::BITVECTOR_SDIVO},
      {"BITVECTOR_ADD", Kind::BITVECTOR_ADD},
      {"BITVECTOR_AND", Kind::BITVECTOR_AND},
      {"BITVECTOR_NOT", Kind::BITVECTOR_NOT},
      {"SELECT", Kind::SELECT},
      {"STORE", Kind::STORE},
      {"APPLY_CONSTRUCTOR", Kind::APPLY_CONSTRUCTOR},
      {"APPLY_SELECTOR", Kind::APPLY_SELECTOR},
      {"APPLY_TESTER", Kind::APPLY_TESTER},
      {"SEXPR", Kind::SEXPR},
      {"BITVECTOR_OR", Kind::BITVECTOR_OR},
      {"BITVECTOR_MULT", Kind::BITVECTOR_MULT},
      {"BITVECTOR_SUB", Kind::BITVECTOR_SUB},
      {"BITVECTOR_SHL", Kind::BITVECTOR_SHL},
      {"BITVECTOR_ULT", Kind::BITVECTOR_ULT},
      {"BITVECTOR_SLE", Kind::BITVECTOR_SLE},
      {"BITVECTOR_CONCAT", Kind::BITVECTOR_CONCAT},
      {"BITVECTOR_REDOR", Kind::BITVECTOR_REDOR},
      {"BITVECTOR_EXTRACT", Kind::BITVECTOR_EXTRACT},
      {"BITVECTOR_ZERO_EXTEND", Kind::BITVECTOR_ZERO_EXTEND},
      {"BITVECTOR_SIGN_EXTEND", Kind::BITVECTOR_SIGN_EXTEND},
      {"BITVECTOR_REPEAT", Kind::BITVECTOR_REPEAT},
      {"BITVECTOR_ROTATE_LEFT", Kind::BITVECTOR_ROTATE_LEFT},
      {"BITVECTOR_ROTATE_RIGHT", Kind::BITVECTOR_ROTATE_RIGHT},
      {"INT_TO_BITVECTOR", Kind::INT_TO_BITVECTOR},
      {"STRING_CONCAT", Kind::STRING_CONCAT},
      {"STRING_LENGTH", Kind::STRING_LENGTH},
      {"STRING_LT", Kind::STRING_LT},
      {"STRING_LEQ", Kind::STRING_LEQ},
      {"STRING_PREFIX", Kind::STRING_PREFIX},
      {"STRING_SUFFIX", Kind::STRING_SUFFIX},
      {"STRING_CONTAINS", Kind::STRING_CONTAINS},
      {"STRING_REPLACE", Kind::STRING_REPLACE},
      {"STRING_REPLACE_ALL", Kind::STRING_REPLACE_ALL},
      {"STRING_IS_DIGIT", Kind::STRING_IS_DIGIT},
      {"STRING_TO_CODE", Kind::STRING_TO_CODE},
      {"STRING_STOI", Kind::STRING_STOI},
      {"STRING_FROM_CODE", Kind::STRING_FROM_CODE},
      {"STRING_ITOS", Kind::STRING_ITOS},
      {"STRING_TO_LOWER", Kind::STRING_TO_LOWER},
      {"STRING_TO_UPPER", Kind::STRING_TO_UPPER},
      {"STRING_REV", Kind::STRING_REV},
      {"STRING_TO_REGEXP", Kind::STRING_TO_REGEXP},
      {"STRING_IN_REGEXP", Kind::STRING_IN_REGEXP},
      {"STRING_SUBSTR", Kind::STRING_SUBSTR},
      {"STRING_CHARAT", Kind::STRING_CHARAT},
      {"STRING_UPDATE", Kind::STRING_UPDATE},
      {"STRING_INDEXOF", Kind::STRING_INDEXOF},
      {"STRING_INDEXOF_RE", Kind::STRING_INDEXOF_RE},
      {"STRING_REPLACE_RE", Kind::STRING_REPLACE_RE},
      {"STRING_REPLACE_RE_ALL", Kind::STRING_REPLACE_RE_ALL},
      {"REGEXP_CONCAT", Kind::REGEXP_CONCAT},
      {"REGEXP_UNION", Kind::REGEXP_UNION},
      {"REGEXP_INTER", Kind::REGEXP_INTER},
      {"REGEXP_DIFF", Kind::REGEXP_DIFF},
      {"REGEXP_STAR", Kind::REGEXP_STAR},
      {"REGEXP_PLUS", Kind::REGEXP_PLUS},
      {"REGEXP_OPT", Kind::REGEXP_OPT},
      {"REGEXP_COMPLEMENT", Kind::REGEXP_COMPLEMENT},
      {"REGEXP_NONE", Kind::REGEXP_NONE},
      {"REGEXP_ALL", Kind::REGEXP_ALL},
      {"REGEXP_ALLCHAR", Kind::REGEXP_ALLCHAR},
      {"REGEXP_RANGE", Kind::REGEXP_RANGE},
      {"REGEXP_REPEAT", Kind::REGEXP_REPEAT},
      {"REGEXP_LOOP", Kind::REGEXP_LOOP},
      {"BOUND_VAR_LIST", Kind::BOUND_VAR_LIST},
      {"FORALL", Kind::FORALL},
      {"EXISTS", Kind::EXISTS},
      {"INST_PATTERN", Kind::INST_PATTERN},
      {"INST_NO_PATTERN", Kind::INST_NO_PATTERN},
      {"INST_PATTERN_LIST", Kind::INST_PATTERN_LIST},
      {"INST_ATTRIBUTE", Kind::INST_ATTRIBUTE},
      {"INST_POOL", Kind::INST_POOL},
      {"INST_ADD_TO_POOL", Kind::INST_ADD_TO_POOL},
      {"SKOLEM_ADD_TO_POOL", Kind::SKOLEM_ADD_TO_POOL},
      {"LAMBDA", Kind::LAMBDA},
      {"WITNESS", Kind::WITNESS},
      {"APPLY_UF", Kind::APPLY_UF},
      {"HO_APPLY", Kind::HO_APPLY},
      {"BITVECTOR_LSHR", Kind::BITVECTOR_LSHR},
      {"CONST_BOOLEAN", Kind::CONST_BOOLEAN},
      {"CONST_RATIONAL", Kind::CONST_RATIONAL},
      {"CONST_INTEGER", Kind::CONST_INTEGER},
      {"UNINTERPRETED_SORT_VALUE", Kind::UNINTERPRETED_SORT_VALUE},
      {"NONLINEAR_MULT", Kind::NONLINEAR_MULT},
      {"DIVISION", Kind::DIVISION},
      {"DIVISION_TOTAL", Kind::DIVISION_TOTAL},
      {"INTS_DIVISION", Kind::INTS_DIVISION},
      {"INTS_DIVISION_TOTAL", Kind::INTS_DIVISION_TOTAL},
      {"INTS_MODULUS", Kind::INTS_MODULUS},
      {"INTS_MODULUS_TOTAL", Kind::INTS_MODULUS_TOTAL},
      {"GEQ", Kind::GEQ},
      {"GT", Kind::GT},
      {"ABS", Kind::ABS},
      {"TO_REAL", Kind::TO_REAL},
      {"TO_INTEGER", Kind::TO_INTEGER},
      {"IS_INTEGER", Kind::IS_INTEGER},
      {"POW2", Kind::POW2},
      {"INTS_ISPOW2", Kind::INTS_ISPOW2},
      {"INTS_LOG2", Kind::INTS_LOG2},
      {"CONST_STRING", Kind::CONST_STRING},
      {"SET_UNION", Kind::SET_UNION},
      {"SET_INTER", Kind::SET_INTER},
      {"SET_MINUS", Kind::SET_MINUS},
      {"SET_SUBSET", Kind::SET_SUBSET},
      {"SET_MEMBER", Kind::SET_MEMBER},
      {"SET_SINGLETON", Kind::SET_SINGLETON},
      {"SET_INSERT", Kind::SET_INSERT},
      {"SET_CHOOSE", Kind::SET_CHOOSE},
      {"SET_IS_EMPTY", Kind::SET_IS_EMPTY},
      {"SET_IS_SINGLETON", Kind::SET_IS_SINGLETON},
      {"SET_CARD", Kind::SET_CARD},
      {"SEQ_UNIT", Kind::SEQ_UNIT},
      {"STRING_UNIT", Kind::STRING_UNIT},
      {"SEQ_NTH", Kind::SEQ_NTH},
      {"CONST_BITVECTOR", Kind::CONST_BITVECTOR},
      {"BITVECTOR_NEG", Kind::BITVECTOR_NEG},
      {"BITVECTOR_XOR", Kind::BITVECTOR_XOR},
      {"BITVECTOR_UDIV", Kind::BITVECTOR_UDIV},
      {"BITVECTOR_UREM", Kind::BITVECTOR_UREM},
      {"BITVECTOR_ASHR", Kind::BITVECTOR_ASHR},
      {"BITVECTOR_SLT", Kind::BITVECTOR_SLT},
      {"BITVECTOR_ULE", Kind::BITVECTOR_ULE},
      {"BITVECTOR_UGT", Kind::BITVECTOR_UGT},
      {"BITVECTOR_SGT", Kind::BITVECTOR_SGT},
      {"BITVECTOR_SGE", Kind::BITVECTOR_SGE},
      {"BITVECTOR_UGE", Kind::BITVECTOR_UGE},
      {"BITVECTOR_UBV_TO_INT", Kind::BITVECTOR_UBV_TO_INT},
      {"BITVECTOR_SBV_TO_INT", Kind::BITVECTOR_SBV_TO_INT},
      {"CONST_BITVECTOR_SYMBOLIC", Kind::CONST_BITVECTOR_SYMBOLIC},
      {"BITVECTOR_SIZE", Kind::BITVECTOR_SIZE},
      {"DIVISIBLE", Kind::DIVISIBLE},
      {"BITVECTOR_BIT", Kind::BITVECTOR_BIT},
      {"APPLY_UPDATER", Kind::APPLY_UPDATER},
      {"DT_SIZE", Kind::DT_SIZE},
      {"DT_HEIGHT_BOUND", Kind::DT_HEIGHT_BOUND},
      {"DT_SIZE_BOUND", Kind::DT_SIZE_BOUND},
      {"DT_SYGUS_EVAL", Kind::DT_SYGUS_EVAL},
      {"TUPLE_PROJECT", Kind::TUPLE_PROJECT},

      {"APPLY_INDEXED_SYMBOLIC", Kind::APPLY_INDEXED_SYMBOLIC},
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

// A value that counts its copies, as a Node counts its references, and
// logs its id when the count reaches 0, as a node becomes a zombie: the k
// operations keep trackers where the c operations keep nodes, and the log
// shows the order in which the context-dependent objects free what they
// hold. The default tracker (-1) is null, and counted by no one.
static std::map<int64_t, int64_t> s_count;
static std::vector<int64_t> s_freed;

struct Tracker
{
  int64_t d_id = -1;
  Tracker() = default;
  explicit Tracker(int64_t id) : d_id(id) { inc(); }
  Tracker(const Tracker& t) : d_id(t.d_id) { inc(); }
  // as NodeTemplate::operator= does
  Tracker& operator=(const Tracker& t)
  {
    if (d_id != t.d_id)
    {
      dec();
      d_id = t.d_id;
      inc();
    }
    return *this;
  }
  ~Tracker() { dec(); }
  bool operator==(const Tracker& t) const { return d_id == t.d_id; }
  bool isNull() const { return d_id < 0; }
  void inc()
  {
    if (d_id >= 0) ++s_count[d_id];
  }
  void dec()
  {
    if (d_id >= 0 && --s_count[d_id] == 0)
    {
      s_freed.push_back(d_id);
    }
  }
};

namespace std {
template <>
struct hash<Tracker>
{
  size_t operator()(const Tracker& t) const { return t.d_id; }
};
}  // namespace std

static std::string show(const Node& n) { return std::to_string(n.getId()); }
static std::string show(const Tracker& t) { return "#" + std::to_string(t.d_id); }

// The context-dependent objects of the c (T = Node) or k (T = Tracker)
// operations.
template <class T>
struct ContextObjects
{
  std::vector<cvc5::context::CDO<T>*> o;
  std::vector<cvc5::context::CDList<T>*> l;
  std::vector<cvc5::context::CDHashMap<T, T>*> m;
  std::vector<cvc5::context::CDHashSet<T>*> h;
  std::vector<cvc5::context::CDInsertHashMap<T, T>*> n;
  std::vector<cvc5::context::CDQueue<T>*> q;
};

// destroys v[k]; the last takes its place
template <class T>
static void destroy(std::vector<T*>& v, size_t k)
{
  T* x = v[k];
  v[k] = v.back();
  v.pop_back();
  x->deleteSelf();
}

// drops the values kept, from the back
template <class T>
static void unpin(std::vector<T>& pins)
{
  while (!pins.empty())
  {
    pins.pop_back();
  }
}

template <class T>
static void pinMap(cvc5::context::CDHashMap<T, T>& m, std::vector<T>& pins)
{
  for (const auto& p : m)
  {
    pins.push_back(p.first);
    pins.push_back(p.second);
  }
}

template <class T>
static void pinInsertMap(cvc5::context::CDInsertHashMap<T, T>& m,
                         std::vector<T>& pins)
{
  for (auto it = m.key_begin(); it != m.key_end(); ++it)
  {
    pins.push_back(*it);
    pins.push_back(m[*it]);
  }
}

template <class T>
static void pinSet(cvc5::context::CDHashSet<T>& h, std::vector<T>& pins)
{
  for (auto it = h.key_begin(); it != h.key_end(); ++it)
  {
    pins.push_back(*it);
  }
}

// A c or k operation on the objects of cs, given its name without the c or
// k; val gives the value of an argument.
template <class T, class V>
static void contextOp(cvc5::context::Context* c,
                      const std::string& op,
                      std::istringstream& in,
                      V val,
                      ContextObjects<T>& cs)
{
  using namespace cvc5::context;
  if (op == "O")
  {
    std::string x;
    in >> x;
    size_t i;
    switch (x[0])
    {
      case 'o':
        if (in >> i)
        {
          cs.o.push_back(new (true) CDO<T>(c, val(i)));
        }
        else
        {
          cs.o.push_back(new (true) CDO<T>(c));
        }
        break;
      case 'l': cs.l.push_back(new (true) CDList<T>(c)); break;
      case 'm': cs.m.push_back(new (true) CDHashMap<T, T>(c)); break;
      case 'h': cs.h.push_back(new (true) CDHashSet<T>(c)); break;
      case 'n': cs.n.push_back(new (true) CDInsertHashMap<T, T>(c)); break;
      default: cs.q.push_back(new (true) CDQueue<T>(c)); break;
    }
    std::cout << "-";
    return;
  }
  if (op == "X")
  {
    std::string x;
    size_t k;
    in >> x >> k;
    std::vector<T> pins;
    switch (x[0])
    {
      case 'o': destroy(cs.o, k); break;
      case 'l': destroy(cs.l, k); break;
      case 'm':
        pinMap(*cs.m[k], pins);
        destroy(cs.m, k);
        break;
      case 'h':
        pinSet(*cs.h[k], pins);
        destroy(cs.h, k);
        break;
      case 'n':
        pinInsertMap(*cs.n[k], pins);
        destroy(cs.n, k);
        break;
      default: destroy(cs.q, k); break;
    }
    unpin(pins);
    std::cout << "-";
    return;
  }
  if (op == "r")
  {
    std::string x;
    size_t k;
    in >> x >> k;
    switch (x[0])
    {
      case 'l':
      {
        CDList<T>& l = *cs.l[k];
        std::cout << "n=" << l.size();
        for (const T& e : l)
        {
          std::cout << " " << show(e);
        }
        break;
      }
      case 'm':
      {
        CDHashMap<T, T>& m = *cs.m[k];
        std::cout << "n=" << m.size();
        for (const auto& p : m)
        {
          std::cout << " " << show(p.first) << " " << show(p.second);
        }
        break;
      }
      case 'h':
      {
        CDHashSet<T>& h = *cs.h[k];
        std::cout << "n=" << h.size();
        for (auto it = h.key_begin(); it != h.key_end(); ++it)
        {
          std::cout << " " << show(*it);
        }
        break;
      }
      case 'n':
      {
        CDInsertHashMap<T, T>& m = *cs.n[k];
        std::cout << "n=" << m.size();
        for (auto it = m.key_begin(); it != m.key_end(); ++it)
        {
          std::cout << " " << show(*it) << " " << show(m[*it]);
        }
        break;
      }
      default:
      {
        CDQueue<T>& q = *cs.q[k];
        std::cout << "n=" << q.size();
        for (auto it = q.begin(); it != q.end(); ++it)
        {
          std::cout << " " << show(*it);
        }
        break;
      }
    }
    return;
  }
  size_t k, i, j;
  in >> k;
  if (op == "s")
  {
    in >> i;
    cs.o[k]->set(val(i));
    std::cout << "-";
  }
  else if (op == "g")
  {
    const T& n = cs.o[k]->get();
    std::cout << (n.isNull() ? "null" : show(n));
  }
  else if (op == "a")
  {
    in >> i;
    cs.l[k]->push_back(val(i));
    std::cout << "-";
  }
  else if (op == "i")
  {
    in >> i >> j;
    std::cout << (cs.m[k]->insert(val(i), val(j)) ? "t" : "f");
  }
  else if (op == "b")
  {
    in >> i >> j;
    (*cs.m[k])[val(i)] = val(j);
    std::cout << "-";
  }
  else if (op == "f")
  {
    in >> i;
    auto it = cs.m[k]->find(val(i));
    std::cout << (it == cs.m[k]->end() ? "end" : show((*it).second));
  }
  else if (op == "c")
  {
    std::vector<T> pins;
    pinMap(*cs.m[k], pins);
    cs.m[k]->clear();
    unpin(pins);
    std::cout << "-";
  }
  else if (op == "j")
  {
    in >> i;
    std::cout << (cs.h[k]->insert(val(i)) ? "t" : "f");
  }
  else if (op == "k")
  {
    in >> i;
    std::cout << (cs.h[k]->contains(val(i)) ? "t" : "f");
  }
  else if (op == "u")
  {
    in >> i >> j;
    std::cout << (cs.n[k]->insert_safe(val(i), val(j)) ? "t" : "f");
  }
  else if (op == "w")
  {
    in >> i;
    T key = val(i);
    std::cout << (cs.n[k]->contains(key) ? show((*cs.n[k])[key]) : "no");
  }
  else if (op == "z")
  {
    in >> i;
    cs.q[k]->push(val(i));
    std::cout << "-";
  }
  else if (op == "x")
  {
    if (cs.q[k]->empty())
    {
      std::cout << "empty";
    }
    else
    {
      cs.q[k]->pop();
      std::cout << "-";
    }
  }
}

// destroys the context-dependent objects
template <class T>
static void destroyAll(ContextObjects<T>& cs)
{
  while (!cs.o.empty()) destroy(cs.o, cs.o.size() - 1);
  while (!cs.l.empty()) destroy(cs.l, cs.l.size() - 1);
  while (!cs.m.empty()) destroy(cs.m, cs.m.size() - 1);
  while (!cs.h.empty()) destroy(cs.h, cs.h.size() - 1);
  while (!cs.n.empty()) destroy(cs.n, cs.n.size() - 1);
  while (!cs.q.empty()) destroy(cs.q, cs.q.size() - 1);
}

// The context of the c and k operations, and their objects.
struct ContextState
{
  cvc5::context::Context* d_context = nullptr;
  ContextObjects<Node> d_nodes;
  ContextObjects<Tracker> d_trackers;
};

// A c or k operation (cP and cQ for either); prints what the trackers
// freed after what the operation prints.
static void contextOp(const std::string& op,
                      std::istringstream& in,
                      std::vector<Node>& live,
                      ContextState& cs)
{
  if (cs.d_context == nullptr)
  {
    cs.d_context = new cvc5::context::Context();
  }
  cvc5::context::Context* c = cs.d_context;
  if (op == "cP" || op == "cQ")
  {
    if (op == "cP")
    {
      c->push();
    }
    else
    {
      c->pop();
    }
    std::cout << "l=" << c->getLevel();
  }
  else if (op[0] == 'c')
  {
    contextOp(
        c, op.substr(1), in, [&](size_t i) { return live[i]; }, cs.d_nodes);
  }
  else
  {
    contextOp(
        c,
        op.substr(1),
        in,
        [](size_t i) { return Tracker(i); },
        cs.d_trackers);
  }
  for (int64_t id : s_freed)
  {
    std::cout << " #" << id;
  }
  s_freed.clear();
  std::cout << "\n";
}

// destroys the context-dependent objects and the context, before the
// NodeManager goes
static void destroyAll(ContextState& cs)
{
  destroyAll(cs.d_nodes);
  destroyAll(cs.d_trackers);
  delete cs.d_context;
}

static cvc5::ProofRewriteRule rewriteRuleOf(const std::string& s)
{
  if (s == "MACRO_ARITH_INT_EQ_CONFLICT") return cvc5::ProofRewriteRule::MACRO_ARITH_INT_EQ_CONFLICT;
  if (s == "MACRO_ARITH_INT_GEQ_TIGHTEN") return cvc5::ProofRewriteRule::MACRO_ARITH_INT_GEQ_TIGHTEN;
  if (s == "MACRO_ARITH_STRING_PRED_ENTAIL") return cvc5::ProofRewriteRule::MACRO_ARITH_STRING_PRED_ENTAIL;
  if (s == "ARITH_STRING_PRED_ENTAIL") return cvc5::ProofRewriteRule::ARITH_STRING_PRED_ENTAIL;
  if (s == "ARITH_STRING_PRED_SAFE_APPROX") return cvc5::ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX;

  if (s == "RE_LOOP_ELIM") return cvc5::ProofRewriteRule::RE_LOOP_ELIM;
  if (s == "RE_EQ_ELIM") return cvc5::ProofRewriteRule::RE_EQ_ELIM;
  if (s == "MACRO_RE_INTER_UNION_INCLUSION") return cvc5::ProofRewriteRule::MACRO_RE_INTER_UNION_INCLUSION;
  if (s == "STR_IN_RE_EVAL") return cvc5::ProofRewriteRule::STR_IN_RE_EVAL;
  if (s == "STR_IN_RE_CONSUME") return cvc5::ProofRewriteRule::STR_IN_RE_CONSUME;
  if (s == "STR_IN_RE_CONCAT_STAR_CHAR") return cvc5::ProofRewriteRule::STR_IN_RE_CONCAT_STAR_CHAR;
  if (s == "STR_IN_RE_SIGMA") return cvc5::ProofRewriteRule::STR_IN_RE_SIGMA;
  if (s == "STR_IN_RE_SIGMA_STAR") return cvc5::ProofRewriteRule::STR_IN_RE_SIGMA_STAR;
  if (s == "MACRO_SUBSTR_STRIP_SYM_LENGTH") return cvc5::ProofRewriteRule::MACRO_SUBSTR_STRIP_SYM_LENGTH;
  if (s == "MACRO_STR_INDEXOF_STRIP_SYM_LENGTH") return cvc5::ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_SYM_LENGTH;
  if (s == "MACRO_STR_INDEXOF_STRIP_CONST_PREFIX") return cvc5::ProofRewriteRule::MACRO_STR_INDEXOF_STRIP_CONST_PREFIX;
  if (s == "MACRO_STR_CTN_CONST_SPLIT") return cvc5::ProofRewriteRule::MACRO_STR_CTN_CONST_SPLIT;
  if (s == "STR_CTN_MULTISET_SUBSET") return cvc5::ProofRewriteRule::STR_CTN_MULTISET_SUBSET;
  if (s == "MACRO_STR_EQ_LEN_UNIFY_PREFIX") return cvc5::ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY_PREFIX;
  if (s == "MACRO_STR_EQ_LEN_UNIFY") return cvc5::ProofRewriteRule::MACRO_STR_EQ_LEN_UNIFY;
  if (s == "STR_INDEXOF_RE_EVAL") return cvc5::ProofRewriteRule::STR_INDEXOF_RE_EVAL;
  if (s == "STR_REPLACE_RE_EVAL") return cvc5::ProofRewriteRule::STR_REPLACE_RE_EVAL;
  if (s == "STR_REPLACE_RE_ALL_EVAL") return cvc5::ProofRewriteRule::STR_REPLACE_RE_ALL_EVAL;
  if (s == "MACRO_STR_CONST_NCTN_CONCAT") return cvc5::ProofRewriteRule::MACRO_STR_CONST_NCTN_CONCAT;
  if (s == "MACRO_STR_IN_RE_INCLUSION") return cvc5::ProofRewriteRule::MACRO_STR_IN_RE_INCLUSION;
  if (s == "MACRO_STR_STRIP_ENDPOINTS") return cvc5::ProofRewriteRule::MACRO_STR_STRIP_ENDPOINTS;
  if (s == "MACRO_STR_SPLIT_CTN") return cvc5::ProofRewriteRule::MACRO_STR_SPLIT_CTN;
  if (s == "MACRO_RE_INTER_UNION_CONST_ELIM") return cvc5::ProofRewriteRule::MACRO_RE_INTER_UNION_CONST_ELIM;
  if (s == "MACRO_STR_COMPONENT_CTN") return cvc5::ProofRewriteRule::MACRO_STR_COMPONENT_CTN;
  if (s == "SEQ_EVAL_OP") return cvc5::ProofRewriteRule::SEQ_EVAL_OP;
  if (s == "RE_INTER_INCLUSION") return cvc5::ProofRewriteRule::RE_INTER_INCLUSION;
  if (s == "RE_UNION_INCLUSION") return cvc5::ProofRewriteRule::RE_UNION_INCLUSION;
  if (s == "STR_OVERLAP_SPLIT_CTN") return cvc5::ProofRewriteRule::STR_OVERLAP_SPLIT_CTN;
  if (s == "STR_OVERLAP_ENDPOINTS_CTN") return cvc5::ProofRewriteRule::STR_OVERLAP_ENDPOINTS_CTN;
  if (s == "STR_OVERLAP_ENDPOINTS_INDEXOF") return cvc5::ProofRewriteRule::STR_OVERLAP_ENDPOINTS_INDEXOF;
  if (s == "STR_OVERLAP_ENDPOINTS_REPLACE") return cvc5::ProofRewriteRule::STR_OVERLAP_ENDPOINTS_REPLACE;
  if (s == "MACRO_BOOL_NNF_NORM") return cvc5::ProofRewriteRule::MACRO_BOOL_NNF_NORM;
  if (s == "MACRO_BOOL_EQ_CONST_EQ") return cvc5::ProofRewriteRule::MACRO_BOOL_EQ_CONST_EQ;
  if (s == "MACRO_BOOL_BV_INVERT_SOLVE") return cvc5::ProofRewriteRule::MACRO_BOOL_BV_INVERT_SOLVE;
  if (s == "NONE") return cvc5::ProofRewriteRule::NONE;
  if (s == "DISTINCT_ELIM") return cvc5::ProofRewriteRule::DISTINCT_ELIM;
  if (s == "DISTINCT_CARD_CONFLICT") return cvc5::ProofRewriteRule::DISTINCT_CARD_CONFLICT;
  if (s == "UBV_TO_INT_ELIM") return cvc5::ProofRewriteRule::UBV_TO_INT_ELIM;
  if (s == "INT_TO_BV_ELIM") return cvc5::ProofRewriteRule::INT_TO_BV_ELIM;
  if (s == "DISTINCT_FALSE") return cvc5::ProofRewriteRule::DISTINCT_FALSE;
  if (s == "DISTINCT_TRUE") return cvc5::ProofRewriteRule::DISTINCT_TRUE;
  if (s == "BETA_REDUCE") return cvc5::ProofRewriteRule::BETA_REDUCE;
  if (s == "LAMBDA_ELIM") return cvc5::ProofRewriteRule::LAMBDA_ELIM;
  if (s == "MACRO_LAMBDA_CAPTURE_AVOID") return cvc5::ProofRewriteRule::MACRO_LAMBDA_CAPTURE_AVOID;
  if (s == "MACRO_BV_EXTRACT_CONCAT") return cvc5::ProofRewriteRule::MACRO_BV_EXTRACT_CONCAT;
  if (s == "MACRO_BV_OR_SIMPLIFY") return cvc5::ProofRewriteRule::MACRO_BV_OR_SIMPLIFY;
  if (s == "MACRO_BV_AND_SIMPLIFY") return cvc5::ProofRewriteRule::MACRO_BV_AND_SIMPLIFY;
  if (s == "MACRO_BV_XOR_SIMPLIFY") return cvc5::ProofRewriteRule::MACRO_BV_XOR_SIMPLIFY;
  if (s == "MACRO_BV_AND_OR_XOR_CONCAT_PULLUP") return cvc5::ProofRewriteRule::MACRO_BV_AND_OR_XOR_CONCAT_PULLUP;
  if (s == "MACRO_BV_MULT_SLT_MULT") return cvc5::ProofRewriteRule::MACRO_BV_MULT_SLT_MULT;
  if (s == "MACRO_BV_CONCAT_EXTRACT_MERGE") return cvc5::ProofRewriteRule::MACRO_BV_CONCAT_EXTRACT_MERGE;
  if (s == "MACRO_BV_CONCAT_CONSTANT_MERGE") return cvc5::ProofRewriteRule::MACRO_BV_CONCAT_CONSTANT_MERGE;
  if (s == "MACRO_BV_EQ_SOLVE") return cvc5::ProofRewriteRule::MACRO_BV_EQ_SOLVE;
  if (s == "BV_UMULO_ELIM") return cvc5::ProofRewriteRule::BV_UMULO_ELIM;
  if (s == "BV_SMULO_ELIM") return cvc5::ProofRewriteRule::BV_SMULO_ELIM;
  if (s == "BV_BITWISE_SLICING") return cvc5::ProofRewriteRule::BV_BITWISE_SLICING;
  if (s == "BV_REPEAT_ELIM") return cvc5::ProofRewriteRule::BV_REPEAT_ELIM;
  if (s == "EXISTS_ELIM") return cvc5::ProofRewriteRule::EXISTS_ELIM;
  if (s == "QUANT_UNUSED_VARS") return cvc5::ProofRewriteRule::QUANT_UNUSED_VARS;
  if (s == "MACRO_QUANT_ELIM_SHADOW") return cvc5::ProofRewriteRule::MACRO_QUANT_ELIM_SHADOW;
  if (s == "MACRO_QUANT_MERGE_PRENEX") return cvc5::ProofRewriteRule::MACRO_QUANT_MERGE_PRENEX;
  if (s == "QUANT_MERGE_PRENEX") return cvc5::ProofRewriteRule::QUANT_MERGE_PRENEX;
  if (s == "MACRO_QUANT_PRENEX") return cvc5::ProofRewriteRule::MACRO_QUANT_PRENEX;
  if (s == "MACRO_QUANT_MINISCOPE") return cvc5::ProofRewriteRule::MACRO_QUANT_MINISCOPE;
  if (s == "QUANT_MINISCOPE_AND") return cvc5::ProofRewriteRule::QUANT_MINISCOPE_AND;
  if (s == "QUANT_MINISCOPE_OR") return cvc5::ProofRewriteRule::QUANT_MINISCOPE_OR;
  if (s == "QUANT_MINISCOPE_ITE") return cvc5::ProofRewriteRule::QUANT_MINISCOPE_ITE;
  if (s == "QUANT_DT_SPLIT") return cvc5::ProofRewriteRule::QUANT_DT_SPLIT;
  if (s == "MACRO_QUANT_DT_VAR_EXPAND") return cvc5::ProofRewriteRule::MACRO_QUANT_DT_VAR_EXPAND;
  if (s == "MACRO_QUANT_PARTITION_CONNECTED_FV") return cvc5::ProofRewriteRule::MACRO_QUANT_PARTITION_CONNECTED_FV;
  if (s == "MACRO_QUANT_VAR_ELIM_EQ") return cvc5::ProofRewriteRule::MACRO_QUANT_VAR_ELIM_EQ;
  if (s == "QUANT_VAR_ELIM_EQ") return cvc5::ProofRewriteRule::QUANT_VAR_ELIM_EQ;
  if (s == "MACRO_QUANT_VAR_ELIM_INEQ") return cvc5::ProofRewriteRule::MACRO_QUANT_VAR_ELIM_INEQ;
  if (s == "MACRO_QUANT_REWRITE_BODY") return cvc5::ProofRewriteRule::MACRO_QUANT_REWRITE_BODY;
  if (s == "MACRO_DT_INST") return cvc5::ProofRewriteRule::MACRO_DT_INST;
  if (s == "DT_COLLAPSE_SELECTOR") return cvc5::ProofRewriteRule::DT_COLLAPSE_SELECTOR;
  if (s == "DT_COLLAPSE_TESTER") return cvc5::ProofRewriteRule::DT_COLLAPSE_TESTER;
  if (s == "DT_COLLAPSE_TESTER_SINGLETON") return cvc5::ProofRewriteRule::DT_COLLAPSE_TESTER_SINGLETON;
  if (s == "MACRO_DT_CONS_EQ") return cvc5::ProofRewriteRule::MACRO_DT_CONS_EQ;
  if (s == "DT_CONS_EQ") return cvc5::ProofRewriteRule::DT_CONS_EQ;
  if (s == "DT_CONS_EQ_CLASH") return cvc5::ProofRewriteRule::DT_CONS_EQ_CLASH;
  if (s == "DT_CYCLE") return cvc5::ProofRewriteRule::DT_CYCLE;
  if (s == "DT_COLLAPSE_UPDATER") return cvc5::ProofRewriteRule::DT_COLLAPSE_UPDATER;
  if (s == "DT_UPDATER_ELIM") return cvc5::ProofRewriteRule::DT_UPDATER_ELIM;
  if (s == "DT_TUPLE_PROJECT_ELIM") return cvc5::ProofRewriteRule::DT_TUPLE_PROJECT_ELIM;
  if (s == "SETS_EVAL_OP") return cvc5::ProofRewriteRule::SETS_EVAL_OP;
  if (s == "ARRAYS_SELECT_CONST") return cvc5::ProofRewriteRule::ARRAYS_SELECT_CONST;
  if (s == "MACRO_ARRAYS_NORMALIZE_OP") return cvc5::ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_OP;
  if (s == "MACRO_ARRAYS_NORMALIZE_CONSTANT") return cvc5::ProofRewriteRule::MACRO_ARRAYS_NORMALIZE_CONSTANT;
  std::abort();
}

/** Whether the overlap rule id may read n's arguments as concatenations. */
static bool overlapsConcatenations(cvc5::ProofRewriteRule id, const Node& n)
{
  if (n.getNumChildren() < 2 || n[0].getKind() != Kind::STRING_CONCAT) { return false; }
  return id == cvc5::ProofRewriteRule::STR_OVERLAP_SPLIT_CTN || n[1].getKind() == Kind::STRING_CONCAT;
}

template <theory::bv::RewriteRuleId RULE>
static std::pair<bool, Node> bvRuleOp(const std::string& op, bool checked, Kind kind, const Node& n)
{
  using namespace theory::bv;
  if (op == "BA") return {RewriteRule<RULE>::applies(n), Node::null()};
  if (op == "BC")
  {
    if (kind == Kind::AND) return {false, ApplyRuleToChildren<Kind::AND, RULE>::template run<true>(n)};
    if (kind == Kind::BITVECTOR_CONCAT) return {false, ApplyRuleToChildren<Kind::BITVECTOR_CONCAT, RULE>::template run<true>(n)};
    std::abort();
  }
  return {false, checked ? RewriteRule<RULE>::template run<true>(n) : RewriteRule<RULE>::template run<false>(n)};
}
static std::pair<bool, Node> bvRule(const std::string& rule, const std::string& op, bool checked, Kind kind, const Node& n)
{
  using namespace theory::bv;
  if (rule == "EmptyRule") return bvRuleOp<EmptyRule>(op, checked, kind, n);
  if (rule == "ConcatFlatten") return bvRuleOp<ConcatFlatten>(op, checked, kind, n);
  if (rule == "ConcatExtractMerge") return bvRuleOp<ConcatExtractMerge>(op, checked, kind, n);
  if (rule == "ConcatConstantMerge") return bvRuleOp<ConcatConstantMerge>(op, checked, kind, n);
  if (rule == "ExtractExtract") return bvRuleOp<ExtractExtract>(op, checked, kind, n);
  if (rule == "ExtractWhole") return bvRuleOp<ExtractWhole>(op, checked, kind, n);
  if (rule == "ExtractConcat") return bvRuleOp<ExtractConcat>(op, checked, kind, n);
  if (rule == "ExtractConstant") return bvRuleOp<ExtractConstant>(op, checked, kind, n);
  if (rule == "FailEq") return bvRuleOp<FailEq>(op, checked, kind, n);
  if (rule == "SimplifyEq") return bvRuleOp<SimplifyEq>(op, checked, kind, n);
  if (rule == "ReflexivityEq") return bvRuleOp<ReflexivityEq>(op, checked, kind, n);
  if (rule == "EvalEquals") return bvRuleOp<EvalEquals>(op, checked, kind, n);
  if (rule == "EvalConcat") return bvRuleOp<EvalConcat>(op, checked, kind, n);
  if (rule == "EvalNot") return bvRuleOp<EvalNot>(op, checked, kind, n);
  if (rule == "EvalMult") return bvRuleOp<EvalMult>(op, checked, kind, n);
  if (rule == "EvalAdd") return bvRuleOp<EvalAdd>(op, checked, kind, n);
  if (rule == "EvalUdiv") return bvRuleOp<EvalUdiv>(op, checked, kind, n);
  if (rule == "EvalUrem") return bvRuleOp<EvalUrem>(op, checked, kind, n);
  if (rule == "EvalShl") return bvRuleOp<EvalShl>(op, checked, kind, n);
  if (rule == "EvalLshr") return bvRuleOp<EvalLshr>(op, checked, kind, n);
  if (rule == "EvalAshr") return bvRuleOp<EvalAshr>(op, checked, kind, n);
  if (rule == "EvalUlt") return bvRuleOp<EvalUlt>(op, checked, kind, n);
  if (rule == "EvalUltBv") return bvRuleOp<EvalUltBv>(op, checked, kind, n);
  if (rule == "EvalUle") return bvRuleOp<EvalUle>(op, checked, kind, n);
  if (rule == "EvalExtract") return bvRuleOp<EvalExtract>(op, checked, kind, n);
  if (rule == "EvalSignExtend") return bvRuleOp<EvalSignExtend>(op, checked, kind, n);
  if (rule == "EvalNeg") return bvRuleOp<EvalNeg>(op, checked, kind, n);
  if (rule == "EvalSlt") return bvRuleOp<EvalSlt>(op, checked, kind, n);
  if (rule == "EvalSltBv") return bvRuleOp<EvalSltBv>(op, checked, kind, n);
  if (rule == "EvalSle") return bvRuleOp<EvalSle>(op, checked, kind, n);
  if (rule == "EvalITEBv") return bvRuleOp<EvalITEBv>(op, checked, kind, n);
  if (rule == "EvalComp") return bvRuleOp<EvalComp>(op, checked, kind, n);
  if (rule == "EvalConstBvSym") return bvRuleOp<EvalConstBvSym>(op, checked, kind, n);
  if (rule == "EvalEagerAtom") return bvRuleOp<EvalEagerAtom>(op, checked, kind, n);
  if (rule == "SizeEliminate") return bvRuleOp<SizeEliminate>(op, checked, kind, n);
  if (rule == "UgtEliminate") return bvRuleOp<UgtEliminate>(op, checked, kind, n);
  if (rule == "UgeEliminate") return bvRuleOp<UgeEliminate>(op, checked, kind, n);
  if (rule == "SgtEliminate") return bvRuleOp<SgtEliminate>(op, checked, kind, n);
  if (rule == "SgeEliminate") return bvRuleOp<SgeEliminate>(op, checked, kind, n);
  if (rule == "SleEliminate") return bvRuleOp<SleEliminate>(op, checked, kind, n);
  if (rule == "UleEliminate") return bvRuleOp<UleEliminate>(op, checked, kind, n);
  if (rule == "SubEliminate") return bvRuleOp<SubEliminate>(op, checked, kind, n);
  if (rule == "RepeatEliminate") return bvRuleOp<RepeatEliminate>(op, checked, kind, n);
  if (rule == "RotateLeftEliminate") return bvRuleOp<RotateLeftEliminate>(op, checked, kind, n);
  if (rule == "RotateRightEliminate") return bvRuleOp<RotateRightEliminate>(op, checked, kind, n);
  if (rule == "NandEliminate") return bvRuleOp<NandEliminate>(op, checked, kind, n);
  if (rule == "NorEliminate") return bvRuleOp<NorEliminate>(op, checked, kind, n);
  if (rule == "XnorEliminate") return bvRuleOp<XnorEliminate>(op, checked, kind, n);
  if (rule == "SdivEliminate") return bvRuleOp<SdivEliminate>(op, checked, kind, n);
  if (rule == "SremEliminate") return bvRuleOp<SremEliminate>(op, checked, kind, n);
  if (rule == "SmodEliminate") return bvRuleOp<SmodEliminate>(op, checked, kind, n);
  if (rule == "ZeroExtendEliminate") return bvRuleOp<ZeroExtendEliminate>(op, checked, kind, n);
  if (rule == "RedorEliminate") return bvRuleOp<RedorEliminate>(op, checked, kind, n);
  if (rule == "RedandEliminate") return bvRuleOp<RedandEliminate>(op, checked, kind, n);
  if (rule == "NegoEliminate") return bvRuleOp<NegoEliminate>(op, checked, kind, n);
  if (rule == "UaddoEliminate") return bvRuleOp<UaddoEliminate>(op, checked, kind, n);
  if (rule == "SaddoEliminate") return bvRuleOp<SaddoEliminate>(op, checked, kind, n);
  if (rule == "UmuloEliminate") return bvRuleOp<UmuloEliminate>(op, checked, kind, n);
  if (rule == "SmuloEliminate") return bvRuleOp<SmuloEliminate>(op, checked, kind, n);
  if (rule == "UsuboEliminate") return bvRuleOp<UsuboEliminate>(op, checked, kind, n);
  if (rule == "SsuboEliminate") return bvRuleOp<SsuboEliminate>(op, checked, kind, n);
  if (rule == "SdivoEliminate") return bvRuleOp<SdivoEliminate>(op, checked, kind, n);
  if (rule == "BitConst") return bvRuleOp<BitConst>(op, checked, kind, n);
  if (rule == "BvIteConstCond") return bvRuleOp<BvIteConstCond>(op, checked, kind, n);
  if (rule == "BvIteEqualChildren") return bvRuleOp<BvIteEqualChildren>(op, checked, kind, n);
  if (rule == "BvIteConstChildren") return bvRuleOp<BvIteConstChildren>(op, checked, kind, n);
  if (rule == "BvIteEqualCond") return bvRuleOp<BvIteEqualCond>(op, checked, kind, n);
  if (rule == "BvIteMergeThenIf") return bvRuleOp<BvIteMergeThenIf>(op, checked, kind, n);
  if (rule == "BvIteMergeElseIf") return bvRuleOp<BvIteMergeElseIf>(op, checked, kind, n);
  if (rule == "BvIteMergeThenElse") return bvRuleOp<BvIteMergeThenElse>(op, checked, kind, n);
  if (rule == "BvIteMergeElseElse") return bvRuleOp<BvIteMergeElseElse>(op, checked, kind, n);
  if (rule == "BvComp") return bvRuleOp<BvComp>(op, checked, kind, n);
  if (rule == "ShlByConst") return bvRuleOp<ShlByConst>(op, checked, kind, n);
  if (rule == "LshrByConst") return bvRuleOp<LshrByConst>(op, checked, kind, n);
  if (rule == "AshrByConst") return bvRuleOp<AshrByConst>(op, checked, kind, n);
  if (rule == "AndOrXorConcatPullUp") return bvRuleOp<AndOrXorConcatPullUp>(op, checked, kind, n);
  if (rule == "XorOnes") return bvRuleOp<XorOnes>(op, checked, kind, n);
  if (rule == "XorZero") return bvRuleOp<XorZero>(op, checked, kind, n);
  if (rule == "NotIdemp") return bvRuleOp<NotIdemp>(op, checked, kind, n);
  if (rule == "UltZero") return bvRuleOp<UltZero>(op, checked, kind, n);
  if (rule == "UltOne") return bvRuleOp<UltOne>(op, checked, kind, n);
  if (rule == "UltOnes") return bvRuleOp<UltOnes>(op, checked, kind, n);
  if (rule == "UltSelf") return bvRuleOp<UltSelf>(op, checked, kind, n);
  if (rule == "UleZero") return bvRuleOp<UleZero>(op, checked, kind, n);
  if (rule == "UleSelf") return bvRuleOp<UleSelf>(op, checked, kind, n);
  if (rule == "ZeroUle") return bvRuleOp<ZeroUle>(op, checked, kind, n);
  if (rule == "UleMax") return bvRuleOp<UleMax>(op, checked, kind, n);
  if (rule == "SltSelf") return bvRuleOp<SltSelf>(op, checked, kind, n);
  if (rule == "MultPow2") return bvRuleOp<MultPow2>(op, checked, kind, n);
  if (rule == "ExtractMultLeadingBit") return bvRuleOp<ExtractMultLeadingBit>(op, checked, kind, n);
  if (rule == "NegIdemp") return bvRuleOp<NegIdemp>(op, checked, kind, n);
  if (rule == "UdivPow2") return bvRuleOp<UdivPow2>(op, checked, kind, n);
  if (rule == "UdivZero") return bvRuleOp<UdivZero>(op, checked, kind, n);
  if (rule == "UdivOne") return bvRuleOp<UdivOne>(op, checked, kind, n);
  if (rule == "UremPow2") return bvRuleOp<UremPow2>(op, checked, kind, n);
  if (rule == "UremOne") return bvRuleOp<UremOne>(op, checked, kind, n);
  if (rule == "UremSelf") return bvRuleOp<UremSelf>(op, checked, kind, n);
  if (rule == "ShiftZero") return bvRuleOp<ShiftZero>(op, checked, kind, n);
  if (rule == "UgtUrem") return bvRuleOp<UgtUrem>(op, checked, kind, n);
  if (rule == "MergeSignExtend") return bvRuleOp<MergeSignExtend>(op, checked, kind, n);
  if (rule == "SignExtendEqConst") return bvRuleOp<SignExtendEqConst>(op, checked, kind, n);
  if (rule == "ZeroExtendUltConst") return bvRuleOp<ZeroExtendUltConst>(op, checked, kind, n);
  if (rule == "SignExtendUltConst") return bvRuleOp<SignExtendUltConst>(op, checked, kind, n);
  if (rule == "IneqElimConversion") return bvRuleOp<IneqElimConversion>(op, checked, kind, n);
  if (rule == "MultSlice") return bvRuleOp<MultSlice>(op, checked, kind, n);
  if (rule == "UltAddOne") return bvRuleOp<UltAddOne>(op, checked, kind, n);
  if (rule == "MultSltMult") return bvRuleOp<MultSltMult>(op, checked, kind, n);
  if (rule == "ExtractNot") return bvRuleOp<ExtractNot>(op, checked, kind, n);
  if (rule == "ExtractSignExtend") return bvRuleOp<ExtractSignExtend>(op, checked, kind, n);
  if (rule == "FlattenAssocCommut") return bvRuleOp<FlattenAssocCommut>(op, checked, kind, n);
  if (rule == "AddCombineLikeTerms") return bvRuleOp<AddCombineLikeTerms>(op, checked, kind, n);
  if (rule == "MultSimplify") return bvRuleOp<MultSimplify>(op, checked, kind, n);
  if (rule == "MultDistribConst") return bvRuleOp<MultDistribConst>(op, checked, kind, n);
  if (rule == "MultDistrib") return bvRuleOp<MultDistrib>(op, checked, kind, n);
  if (rule == "SolveEq") return bvRuleOp<SolveEq>(op, checked, kind, n);
  if (rule == "BitwiseEq") return bvRuleOp<BitwiseEq>(op, checked, kind, n);
  if (rule == "NegSub") return bvRuleOp<NegSub>(op, checked, kind, n);
  if (rule == "NegAdd") return bvRuleOp<NegAdd>(op, checked, kind, n);
  if (rule == "AndSimplify") return bvRuleOp<AndSimplify>(op, checked, kind, n);
  if (rule == "FlattenAssocCommutNoDuplicates") return bvRuleOp<FlattenAssocCommutNoDuplicates>(op, checked, kind, n);
  if (rule == "OrSimplify") return bvRuleOp<OrSimplify>(op, checked, kind, n);
  if (rule == "XorSimplify") return bvRuleOp<XorSimplify>(op, checked, kind, n);
  if (rule == "BitwiseSlicing") return bvRuleOp<BitwiseSlicing>(op, checked, kind, n);
  std::abort();
}
static Node bvLinear(const Node& n)
{
  using namespace theory::bv;
  return LinearRewriteStrategy<
    RewriteRule<ConcatFlatten>,
    RewriteRule<ConcatExtractMerge>,
    RewriteRule<ConcatConstantMerge>,
    RewriteRule<ExtractExtract>,
    RewriteRule<ExtractWhole>,
    RewriteRule<ExtractConcat>,
    RewriteRule<ExtractConstant>,
    RewriteRule<FailEq>,
    RewriteRule<SimplifyEq>,
    RewriteRule<ReflexivityEq>,
    RewriteRule<EvalConcat>,
    RewriteRule<EvalNot>,
    RewriteRule<EvalAdd>,
    RewriteRule<EvalMult>,
    RewriteRule<EvalNeg>,
    RewriteRule<EvalUdiv>,
    RewriteRule<EvalUrem>,
    RewriteRule<EvalUlt>,
    RewriteRule<EvalEquals>,
    RewriteRule<EmptyRule>  >::apply(n);
}

// A resource manager and what it is connected to (HM)
struct ResourceCase
{
  struct Counter : Listener
  {
    void notify() override { d_count++; }
    size_t d_count = 0;
  };
  Options d_options;
  StatisticsRegistry d_registry{true, false, false};
  std::unique_ptr<ResourceManager> d_manager{
      new ResourceManager(d_registry, d_options)};
  Counter d_counter;
  size_t d_polls = 0;
  bool d_requested = false;
  AverageStat d_average = d_registry.registerAverage("other::average");
  HistogramStat<int64_t> d_numbers =
      d_registry.registerHistogram<int64_t>("other::numbers", false);
  HistogramStat<Kind> d_kinds =
      d_registry.registerHistogram<Kind>("other::kinds");
  IntStat d_count = d_registry.registerInt("other::count", false);
};

static void resourceOp(std::istream& in,
                       std::vector<std::unique_ptr<ResourceCase>>& cases)
{
  static const std::map<std::string, theory::InferenceId> inferences = [] {
    std::map<std::string, theory::InferenceId> res;
    for (size_t i = 0; i <= static_cast<size_t>(theory::InferenceId::UNKNOWN);
         i++)
    {
      theory::InferenceId id = static_cast<theory::InferenceId>(i);
      res.emplace(theory::toString(id), id);
    }
    return res;
  }();
  static const std::map<std::string, Resource> resources = [] {
    std::map<std::string, Resource> res;
    for (size_t i = 0; i < static_cast<size_t>(Resource::Unknown); i++)
    {
      Resource r = static_cast<Resource>(i);
      res.emplace(toString(r), r);
    }
    return res;
  }();
  auto tf = [](bool b) { return b ? "t" : "f"; };
  std::string action, x, y;
  size_t m, n;
  in >> action;
  if (action == "new")
  {
    cases.emplace_back(new ResourceCase);
    ResourceCase* c = cases.back().get();
    c->d_manager->registerListener(&c->d_counter);
    m = cases.size() - 1;
  }
  else
  {
    in >> m;
  }
  ResourceCase& c = *cases[m];
  std::stringstream text;
  bool diff = false;
  if (action == "limits")
  {
    in >> c.d_options.write_base().cumulativeResourceLimit
        >> c.d_options.write_base().perCallResourceLimit;
  }
  else if (action == "begin") { c.d_manager->beginCall(); }
  else if (action == "refresh") { c.d_manager->refresh(); }
  else if (action == "enable") { in >> x; c.d_manager->setEnabled(x == "t"); }
  else if (action == "spend")
  {
    in >> x >> n;
    for (size_t i = 0; i < n; i++) c.d_manager->spendResource(resources.at(x));
    text << " spent:" << c.d_manager->getResource(resources.at(x));
  }
  else if (action == "infer")
  {
    in >> x >> n;
    for (size_t i = 0; i < n; i++) c.d_manager->spendResource(inferences.at(x));
  }
  else if (action == "terminator")
  {
    in >> x;
    if (x == "-") { c.d_manager->setTerminator(nullptr); }
    else
    {
      size_t from = c.d_polls + std::stoul(x);
      c.d_manager->setTerminator([&c, from] { return ++c.d_polls >= from; });
    }
  }
  else if (action == "parent")
  {
    in >> x;
    c.d_manager->setParent(x == "-" ? nullptr : cases[std::stoul(x)]->d_manager.get());
  }
  else if (action == "check")
  {
    in >> n;
    text << " requested:";
    for (size_t i = 0; i < n; i++) text << tf(c.d_manager->terminationRequested());
  }
  else if (action == "close") { c.d_manager.reset(); }
  else if (action == "average") { int64_t p, q; in >> p >> q; c.d_average << static_cast<double>(p) / static_cast<double>(q); }
  else if (action == "number") { int64_t k; in >> k; c.d_numbers << k; }
  else if (action == "kind") { in >> x; c.d_kinds << kindOf(x); }
  else if (action == "count") { int64_t k; in >> k; c.d_count = k; }
  else if (action == "flags") { in >> x >> y; c.d_registry.setStatsInternal(x == "t"); c.d_registry.setStatsAll(y == "t"); }
  else if (action == "snapshot") { c.d_registry.storeSnapshot(); }
  else if (action == "diff") { diff = true; }
  text << " notified:" << c.d_counter.d_count << " polls:" << c.d_polls;
  if (c.d_manager)
  {
    text << " limit:" << tf(c.d_manager->limitOn())
         << " resources:" << tf(c.d_manager->outOfResources())
         << " time:" << tf(c.d_manager->outOfTime());
  }
  text << "\n";
  if (diff) { c.d_registry.printDiff(text); }
  else { c.d_registry.print(text); }
  std::string res = text.str();
  std::replace(res.begin(), res.end(), '\n', ';');
  std::cout << "hm=" << res << "\n";
}

#include "compare-proofs.inc"
#include "compare-equality.inc"

int main()
{
  NodeManager nm;
  SkolemManager* sm = nm.getSkolemManager();
  std::vector<Node> live;
  std::unique_ptr<ProofCases> proofCases;
  equality_cases::Cases* equalityCases = nullptr;
  std::vector<theory::arith::ArithSubs> arithSubstitutions;
  std::vector<std::unique_ptr<theory::strings::ArithEntail>> arithEntails;
  std::vector<std::unique_ptr<theory::strings::RegExpEntail>> regexpEntails;
  std::vector<std::unique_ptr<theory::strings::SkolemCache>> skolemCaches;
  std::vector<std::unique_ptr<Subs>> substitutions;
  // SubstitutionMaps, and the context that SM push and pop change
  cvc5::context::Context smContext;
  std::vector<std::unique_ptr<theory::SubstitutionMap>> substitutionMaps;
  std::vector<theory::arith::PolyNorm> polys;
  std::vector<std::map<Node,Node>> msums;
  std::vector<theory::arith::rewriter::Sum> sums;
  ContextState cs;
  cvc5::context::Context quantContext;
  auto quantAttributes = std::make_unique<theory::quantifiers::QuantAttributes>(&quantContext);
  theory::quantifiers::QAttributes qa;
  std::vector<std::unique_ptr<theory::QuantPhaseReq>> phaseRequirements;
  std::vector<std::unique_ptr<theory::quantifiers::BvInverter>> bvInverters;
  std::vector<std::vector<uint32_t>> bvPaths;
  std::unique_ptr<theory::builtin::TheoryBuiltinRewriter> builtin;
  std::unique_ptr<theory::booleans::TheoryBoolRewriter> boolean;
  std::unique_ptr<theory::uf::TheoryUfRewriter> uf;
  std::unique_ptr<theory::bv::TheoryBVRewriter> bv;
  std::unique_ptr<Env> arithEnv;
  std::unique_ptr<theory::arith::OperatorElim> opElim;
  std::unique_ptr<theory::arith::ArithRewriter> arith;
  std::unique_ptr<theory::strings::ArithEntail> stringsArithEntail;
  std::unique_ptr<theory::strings::StringsEntail> stringsEntail;
  std::unique_ptr<theory::strings::StringsRewriter> strings;
  std::unique_ptr<theory::arrays::TheoryArraysRewriter> arrays;
  std::unique_ptr<theory::sets::TheorySetsRewriter> sets;
  std::unique_ptr<theory::strings::SequencesStatistics> stringsStatistics;
  Options dtOptions;
  theory::Evaluator dtEvaluator(nullptr);
  std::unique_ptr<theory::datatypes::DatatypesRewriter> datatypesRewriter;
  Options quantOptions;
  quantOptions.write_quantifiers().varEntEqElimQuant = false;
  std::unique_ptr<theory::quantifiers::QuantifiersRewriter> quantRewriter;
  std::vector<std::unique_ptr<ResourceCase>> resourceCases;
  // printed with its internal and its unchanged statistics
  StatisticsRegistry registry(true, true, false);
  Options resourceOptions;
  ResourceManager resourceManager(registry, resourceOptions);
  theory::Rewriter rr(&nm);
  rr.*resourceManagerOf(RewriterResourceManager()) = &resourceManager;
  std::string line;
  while (std::getline(std::cin, line))
  {
    std::istringstream in(line);
    std::string op;
    in >> op;
    if (op[0] == 'c' || op[0] == 'k')
    {
      contextOp(op, in, live, cs);
      continue;
    }
    if (op == "EQ")
    {
      // left to the end of the process: the engines outlive their uses
      if (!equalityCases) equalityCases = new equality_cases::Cases(nm);
      equalityCases->op(in, live);
      continue;
    }
    if(op=="PF" || op=="PC" || op=="PA" || op=="PD" || op=="PB" || op=="DB" || op=="PG" || op=="TN") {
      if(!proofCases)proofCases.reset(new ProofCases(nm,rr,registry));
      proofCases->op(op,in,live);continue;
    }
    if (op == "BV") {
      std::string action; in >> action;
      if (action=="new") { bvInverters.push_back(std::make_unique<theory::quantifiers::BvInverter>()); bvPaths.emplace_back(); std::cout << "-\n"; continue; }
      Node n; size_t e=0,i,j;
      if (action=="variable") { std::string sort; in >> e >> sort; n=bvInverters[e]->getSolveVariable(sortOf(nm,sort)); }
      else if (action=="path") { in >> e >> i >> j; bvPaths[e].clear(); uint32_t p; while(in >> p) bvPaths[e].push_back(p); n=bvInverters[e]->getPathToPv(live[i],live[j],bvPaths[e]); }
      else if (action=="solve") { in >> e >> i >> j; n=bvInverters[e]->solveBvLit(live[i],live[j],bvPaths[e],nullptr); }
      else if (action=="invert") { in >> i >> j; std::unordered_set<Kind> disallowed{Kind::BITVECTOR_CONCAT}; n=theory::booleans::TheoryBoolRewriter::getBvInvertSolve(&nm,live[i],live[j],disallowed); }
      else throw std::runtime_error("unknown inverter command " + action);
      std::cout << "cv= " << n.getId() << " path:";
      if (action=="path" || action=="solve") { for(size_t p=0;p<bvPaths[e].size();p++) {if(p) std::cout << ","; std::cout << bvPaths[e][p];} }
      else std::cout << "-";
      std::cout << " p= " << n << "\n"; live.push_back(n); continue;
    }
    if (op == "BI") {
      namespace bi = theory::quantifiers::utils;
      std::string mode,kind; int pol; size_t i,xi,si,ti,vi;
      in >> mode >> pol >> kind >> i >> xi >> si >> ti >> vi;
      Kind litk=kindOf(kind); Node x=live[xi],s=live[si],t=live[ti],sv_t=live[vi],n;
      if (mode=="mult") n=bi::getICBvMult(pol!=0,litk,Kind::BITVECTOR_MULT,i,x,s,t);
      else if (mode=="urem") n=bi::getICBvUrem(pol!=0,litk,Kind::BITVECTOR_UREM,i,x,s,t);
      else if (mode=="udiv") n=bi::getICBvUdiv(pol!=0,litk,Kind::BITVECTOR_UDIV,i,x,s,t);
      else if (mode=="and") n=bi::getICBvAndOr(pol!=0,litk,Kind::BITVECTOR_AND,i,x,s,t);
      else if (mode=="or") n=bi::getICBvAndOr(pol!=0,litk,Kind::BITVECTOR_OR,i,x,s,t);
      else if (mode=="lshr") n=bi::getICBvLshr(pol!=0,litk,Kind::BITVECTOR_LSHR,i,x,s,t);
      else if (mode=="ashr") n=bi::getICBvAshr(pol!=0,litk,Kind::BITVECTOR_ASHR,i,x,s,t);
      else if (mode=="shl") n=bi::getICBvShl(pol!=0,litk,Kind::BITVECTOR_SHL,i,x,s,t);
      else if (mode=="sext") n=bi::getICBvSext(pol!=0,litk,i,x,sv_t,t);
      else throw std::runtime_error("unknown inversion condition " + mode);
      std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n); continue;
    }
    if (op == "QO") {
      std::string key,val; in >> key >> val;
      if (key == "reset") quantOptions.copyValues(Options());
      else {
        auto& q = quantOptions.write_quantifiers();
        if (key == "miniscope") q.miniscopeQuant = val == "off" ? options::MiniscopeQuantMode::OFF : val == "conj" ? options::MiniscopeQuantMode::CONJ : val == "fv" ? options::MiniscopeQuantMode::FV : val == "agg" ? options::MiniscopeQuantMode::AGG : options::MiniscopeQuantMode::CONJ_AND_FV;
        else if (key == "ite") q.iteLiftQuant = val == "none" ? options::IteLiftQuantMode::NONE : val == "all" ? options::IteLiftQuantMode::ALL : options::IteLiftQuantMode::SIMPLE;
        else if (key == "strict") q.userPatternsQuant = val == "1" ? options::UserPatMode::STRICT : options::UserPatMode::TRUST;
        else if (key == "fmf") q.prenexQuant = options::PrenexQuantMode::NONE;
        else if (key == "miniscopeUser") q.miniscopeQuantUser = val == "1";
        else if (key == "prenexUser") q.prenexQuantUser = val == "1";
        else if (key == "var") q.varElimQuant = val == "1";
        else if (key == "ineq") q.varIneqElimQuant = val == "1";
        else throw std::runtime_error("unknown quantifier option");
      }
      quantOptions.write_quantifiers().varEntEqElimQuant = false;
      std::cout << "-\n"; continue;
    }
    if (op == "QW") {
      using theory::quantifiers::QuantifiersRewriter;
      std::string key; size_t i,j; in >> key >> i; const Node& n=live[i];
      auto tf=[](bool b) { return b ? "t" : "f"; };
      if (key == "info") std::cout << "qw= literal:" << tf(QuantifiersRewriter::isLiteral(n)) << " closure:" << tf(expr::hasClosure(n)) << " standard:" << tf(n.getKind() == Kind::FORALL && QuantifiersRewriter::isStandard(n,quantOptions)) << "\n";
      else {in >> j; std::cout << "qw= safe:" << tf(QuantifiersRewriter::isSafeSubsTerm(n,live[j])) << "\n";}
      continue;
    }
    if (op == "QS") {
      size_t i,index; in >> i >> index;
      Node n = theory::quantifiers::QuantDSplit::split(&nm,live[i],index);
      std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n); continue;
    }
    if (op == "QP") {
      using theory::QuantPhaseReq;
      std::string action; in >> action;
      auto b = [](bool v) { return v ? "t" : "f"; };
      if (action == "new") {
        std::string value; in >> value;
        if (value == "-") phaseRequirements.push_back(std::make_unique<QuantPhaseReq>());
        else { int eq; in >> eq; phaseRequirements.push_back(std::make_unique<QuantPhaseReq>(live[std::stoul(value)],eq != 0)); }
        std::cout << "-\n";
      }
      else if (action == "drop") { size_t i; in >> i; phaseRequirements[i].reset(); std::cout << "-\n"; }
      else if (action == "init") { size_t i,j; int eq; in >> i >> j >> eq; phaseRequirements[i]->initialize(live[j],eq != 0); std::cout << "-\n"; }
      else if (action == "query") { size_t i,j; in >> i >> j; auto& pr = *phaseRequirements[i]; std::cout << "qp= known:" << b(pr.isPhaseReq(live[j])) << " value:" << b(pr.getPhaseReq(live[j])) << "\n"; }
      else if (action == "state") {
        size_t i; in >> i; auto& pr = *phaseRequirements[i];
        std::cout << "cv= phase";
        for (auto& p : pr.d_phase_reqs) std::cout << " " << p.first.getId() << " " << b(p.second);
        std::cout << " eq";
        for (auto& p : pr.d_phase_reqs_equality) std::cout << " " << p.first.getId() << " " << b(p.second);
        std::cout << " term";
        for (auto& p : pr.d_phase_reqs_equality_term) std::cout << " " << p.first.getId() << " " << p.second.getId();
        std::cout << "\n";
      }
      else if (action == "polarity" || action == "entail") {
        size_t i,child; int hp,p; in >> i >> child >> hp >> p; bool has = true,pol = true;
        if (action == "polarity") QuantPhaseReq::getPolarity(live[i],child,hp != 0,p != 0,has,pol);
        else QuantPhaseReq::getEntailPolarity(live[i],child,hp != 0,p != 0,has,pol);
        std::cout << "qp= has:" << b(has) << " pol:" << b(pol) << "\n";
      }
      else throw std::runtime_error("unknown phase requirement operation " + action);
      continue;
    }
    if (op == "QA") {
      using namespace theory::quantifiers;
      std::string action; in >> action;
      auto b = [](bool v) { return v ? "t" : "f"; };
      if (action == "reset") { quantAttributes = std::make_unique<QuantAttributes>(&quantContext); std::cout << "-\n"; }
      else if (action == "clear") { qa = QAttributes(); std::cout << "-\n"; }
      else if (action == "set") {
        std::string attr; size_t i,j; in >> attr >> i; std::vector<Node> values; while(in >> j) values.push_back(live[j]);
        QuantAttributes::setUserAttribute(attr,live[i],values); std::cout << "-\n";
      }
      else if (action == "sygus") { size_t i; int flag; in >> i >> flag; live[i].setAttribute(theory::SygusAttribute(),flag != 0); std::cout << "-\n"; }
      else if (action == "side") { size_t i,j; in >> i >> j; live[i].setAttribute(theory::SygusSideConditionAttribute(),live[j]); std::cout << "-\n"; }
      else if (action == "id") { size_t i; uint64_t id; in >> i >> id; live[i].setAttribute(theory::QuantIdNumAttribute(),id); std::cout << "-\n"; }
      else if (action == "setlevel") { size_t i; uint64_t level; in >> i >> level; QuantAttributes::setInstantiationLevelAttr(live[i],level); std::cout << "-\n"; }
      else if (action == "level") { size_t i; uint64_t level; in >> i >> level; bool has = QuantAttributes::getInstantiationLevel(live[i],level); std::cout << "qa= has:" << b(has) << " level:" << level << "\n"; }
      else if (action == "compute" || action == "accum") {
        size_t i; in >> i; QAttributes fresh; QAttributes& a = action == "compute" ? fresh : qa;
        QuantAttributes::computeQuantAttributes(live[i],a);
        std::cout << "cv= " << a.d_ipl.getId() << " " << a.d_sygusSideCondition.getId() << " " << a.d_name.getId() << " " << a.d_qid_num.getId()
          << " p= pattern:" << b(a.d_hasPattern) << " pool:" << b(a.d_hasPool) << " sygus:" << b(a.d_sygus) << " inst:" << a.d_qinstLevel
          << " preserve:" << b(a.d_preserveStructure) << " elim:" << b(a.d_quant_elim) << " partial:" << b(a.d_quant_elim_partial)
          << " bounded:" << b(a.d_isQuantBounded) << " standard:" << b(a.isStandard()) << "\n";
      }
      else if (action == "cache") { size_t i; in >> i; quantAttributes->computeAttributes(live[i]); std::cout << "-\n"; }
      else if (action == "query") {
        size_t i; in >> i; Node q = live[i];
        std::cout << "cv= " << quantAttributes->getQuantName(q).getId() << " " << quantAttributes->getQuantIdNumNode(q).getId()
          << " p= sygus:" << b(quantAttributes->isSygus(q)) << " inst:" << quantAttributes->getQuantInstLevel(q)
          << " elim:" << b(quantAttributes->isQuantElim(q)) << " partial:" << b(quantAttributes->isQuantElimPartial(q))
          << " bounded:" << b(quantAttributes->isQuantBounded(q)) << " id:" << quantAttributes->getQuantIdNum(q)
          << " text:" << quantAttributes->quantToString(q) << "\n";
      }
      else if (action == "check") { size_t i; in >> i; std::cout << "qa= sygus:" << b(QuantAttributes::checkSygusConjecture(live[i])) << " pattern:" << b(QuantAttributes::hasPattern(live[i])) << "\n"; }
      else if (action == "annotation") { size_t i; in >> i; std::cout << "qa= sygus:" << b(QuantAttributes::checkSygusConjectureAnnotation(live[i])) << "\n"; }
      else {
        Node n;
        if (action == "attr") { std::string at; in >> at; n = at == "preserve" ? QuantAttributes::mkAttrPreserveStructure(&nm) : QuantAttributes::mkAttrQuantifierElimination(&nm); }
        else if (action == "named") { std::string k,name; size_t i,j; in >> k >> i >> j >> name; n = mkNamedQuant(kindOf(k),live[i],live[j],name); }
        else if (action == "bounded") { size_t i,j; in >> i >> j; n = BoundedIntegers::mkBoundedForall(&nm,live[i],live[j]); }
        else throw std::runtime_error("unknown quantifier attribute operation " + action);
        std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);
      }
      continue;
    }
    if (op == "DP") {
      std::string name,sort; in >> name >> sort;
      TypeNode param = nm.mkSort(name+"_T");
      DType dt(name,std::vector<TypeNode>{param});
      auto nil = std::make_shared<DTypeConstructor>(name+"_nil"); dt.addConstructor(nil);
      auto cons = std::make_shared<DTypeConstructor>(name+"_cons");
      cons->addArg(name+"_head",param); cons->addArgSelf(name+"_tail"); dt.addConstructor(cons);
      TypeNode generic = nm.mkDatatypeType(dt);
      TypeNode actual = sortOf(nm,sort);
      TypeNode instance = generic.instantiate({actual});
      std::cout << generic.getId() << " " << instance.getId() << "\n";
      datatypes.push_back(generic); datatypes.push_back(instance); continue;
    }
    if (op == "DH") {
      std::string action; in >> action;
      if (action == "options") {
        int flag; in >> flag; dtOptions.write_datatypes().dtSharedSelectors = flag != 0;
        std::cout << "-\n"; continue;
      }
      Node n;
      if (action == "project-op") {
        std::vector<uint32_t> indices; uint32_t i; while(in >> i) indices.push_back(i);
        n = nm.mkConst(Kind::TUPLE_PROJECT_OP,ProjectOp(indices));
      } else {
        size_t i; in >> i;
        if (action == "normalize") n = theory::datatypes::DatatypesRewriter::normalizeConstant(live[i]);
        else if (action == "expand") n = datatypesRewriter->expandDefinition(live[i]);
        else if (action == "updater") n = datatypesRewriter->expandUpdater(live[i]);
        else if (action == "selector") { int flag; in >> flag; n = theory::datatypes::DatatypesRewriter::expandApplySelector(live[i],flag != 0); }
        else if (action == "projection") { std::vector<uint32_t> indices; uint32_t j; while(in >> j) indices.push_back(j); n = theory::datatypes::TupleUtils::getTupleProjection(indices,live[i]); }
        else std::abort();
      }
      if (n.isNull()) std::cout << "cv= null\n";
      else std::cout << "cv= " << n.getId() << " p= " << n << "\n";
      live.push_back(n); continue;
    }
    if (op == "SN") {
      using theory::sets::NormalForm;
      std::string action; in >> action;
      if (action == "normal" || action == "elements") {
        size_t i; in >> i;
        if (action == "normal") std::cout << "sn= " << (NormalForm::checkNormalConstant(live[i]) ? "t" : "f") << "\n";
        else {
          auto elements = NormalForm::getElementsFromNormalConstant(live[i]);
          std::cout << "sn= count:" << elements.size();
          for (const auto& n : elements) std::cout << " " << n.getId();
          std::cout << "\n";
        }
        continue;
      }
      Node n;
      if (action == "empty") {
        std::string sort; in >> sort;
        n = nm.mkConst(EmptySet(sortOf(nm,sort)));
      } else if (action == "from") {
        std::string sort; char mode; in >> sort >> mode;
        TypeNode tn = sortOf(nm,sort); size_t i;
        if (mode == 'n') {
          std::set<Node> elements; while (in >> i) elements.insert(live[i]);
          n = NormalForm::elementsToSet(elements,tn);
        } else {
          std::set<TNode> elements; while (in >> i) elements.insert(live[i]);
          n = NormalForm::elementsToSet(elements,tn);
        }
      } else if (action == "bop") {
        std::string kind,sort,index; in >> kind >> sort >> index;
        Kind k = kindOf(kind); TypeNode tn = sortOf(nm,sort);
        std::vector<Node> els; size_t i; while (in >> i) els.push_back(live[i]);
        n = index == "-" ? NormalForm::mkBop(k,els,tn) : NormalForm::mkBop(k,els,tn,std::stoul(index));
      } else if (action == "characteristic") {
        size_t i,count; in >> i >> count; n = NormalForm::getCharacteristicSet(&nm,live[i],count);
      } else if (action == "equality") {
        size_t i; in >> i; n = sets->rewriteEquality(live[i]);
      } else if (action == "membership") {
        size_t i; in >> i; n = sets->rewriteMembershipBinaryOp(live[i]);
      } else { std::abort(); }
      std::cout << "cv= " << n.getId() << " p= " << n << "\n";
      live.push_back(n); continue;
    }
    if (op == "SW") {
      using theory::strings::Word;
      std::string action; in >> action;
      auto tf=[](bool b) {return b ? "t" : "f";};
      if (action == "chars") {size_t i; in >> i; auto chars=Word::getChars(live[i]); std::cout << "sw= len:" << chars.size(); for (const Node& c:chars) std::cout << " " << c.getId(); std::cout << " p= "; for (size_t j=0;j<chars.size();j++) std::cout << (j ? " | " : "") << chars[j]; std::cout << "\n"; live.insert(live.end(),chars.begin(),chars.end()); continue;}
      if (action == "split") {size_t i,j,index; bool rev; in >> i >> j >> rev >> index; Node n=Word::splitConstant(live[i],live[j],index,rev); std::cout << "sw= index:" << index << " " << n.getId() << " p= " << n << "\n"; live.push_back(n); continue;}
      if (action == "length" || action == "find" || action == "rfind" || action == "overlap" || action == "roverlap") {
        size_t i,j,value; std::string start; in >> i;
        if (action == "length") value=Word::getLength(live[i]);
        else {in >> j >> start;
          if (action == "find") value=start == "-" ? Word::find(live[i],live[j]) : Word::find(live[i],live[j],std::stoul(start));
          else if (action == "rfind") value=start == "-" ? Word::rfind(live[i],live[j]) : Word::rfind(live[i],live[j],std::stoul(start));
          else if (action == "overlap") value=Word::overlap(live[i],live[j]);
          else value=Word::roverlap(live[i],live[j]);
        }
        std::cout << "sw= value:" << value << "\n"; continue;
      }
      if (action == "isempty" || action == "repeated" || action == "strncmp" || action == "rstrncmp" || action == "hasprefix" || action == "hassuffix" || action == "hasoverlap" || action == "bidirectional") {
        size_t i,j,n; bool value,rev; in >> i;
        if (action == "isempty") value=Word::isEmpty(live[i]);
        else if (action == "repeated") value=Word::isRepeated(live[i]);
        else {in >> j;
          if (action == "strncmp" || action == "rstrncmp") {in >> n; value=action == "strncmp" ? Word::strncmp(live[i],live[j],n) : Word::rstrncmp(live[i],live[j],n);}
          else if (action == "hasprefix") value=Word::hasPrefix(live[i],live[j]);
          else if (action == "hassuffix") value=Word::hasSuffix(live[i],live[j]);
          else if (action == "hasoverlap") {in >> rev; value=Word::hasOverlap(live[i],live[j],rev);}
          else value=Word::hasBidirectionalOverlap(live[i],live[j]);
        }
        std::cout << "sw= " << tf(value) << "\n"; continue;
      }
      Node n;
      if (action == "empty") {std::string t; in >> t; n=Word::mkEmptyWord(sortOf(nm,t));}
      else if (action == "sequence") {std::string t; in >> t; TypeNode type=sortOf(nm,t); std::vector<Node> elems; size_t i; while(in >> i) elems.push_back(live[i]); n=nm.mkConst(Sequence(type,elems));}
      else if (action == "flatten") {std::vector<Node> xs; size_t i; while(in >> i) xs.push_back(live[i]); n=Word::mkWordFlatten(xs);}
      else {size_t i,j,k; std::string len; in >> i;
        if (action == "reverse") n=Word::reverse(live[i]);
        else {in >> j;
          if (action == "nth") n=Word::getNth(live[i],j);
          else if (action == "prefix") n=Word::prefix(live[i],j);
          else if (action == "suffix") n=Word::suffix(live[i],j);
          else if (action == "substr") {in >> len; n=len == "-" ? Word::substr(live[i],j) : Word::substr(live[i],j,std::stoul(len));}
          else if (action == "update") {in >> k; n=Word::update(live[i],j,live[k]);}
          else if (action == "replace") {in >> k; n=Word::replace(live[i],live[j],live[k]);}
          else throw std::runtime_error("unknown word action");
        }
      }
      std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n); continue;
    }
    if (op == "SU") {
      using theory::strings::SkolemCache;
      namespace su = theory::strings::utils;
      std::string action; in >> action;
      auto tf=[](bool b) {return b ? "t" : "f";};
      auto ids=[](const char* name,const std::vector<Node>& v) {std::cout << " " << name << ":" << v.size(); for (const Node& n:v) std::cout << " " << n.getId();};
      static const std::map<std::string,SkolemCache::StringSkolemId> skolemIds = {
        {"SK_PURIFY",SkolemCache::SK_PURIFY}, {"SK_ID_C_SPT",SkolemCache::SK_ID_C_SPT}, {"SK_ID_C_SPT_REV",SkolemCache::SK_ID_C_SPT_REV},
        {"SK_ID_VC_SPT",SkolemCache::SK_ID_VC_SPT}, {"SK_ID_VC_SPT_REV",SkolemCache::SK_ID_VC_SPT_REV},
        {"SK_ID_V_UNIFIED_SPT",SkolemCache::SK_ID_V_UNIFIED_SPT}, {"SK_ID_V_UNIFIED_SPT_REV",SkolemCache::SK_ID_V_UNIFIED_SPT_REV},
        {"SK_FIRST_CTN_PRE",SkolemCache::SK_FIRST_CTN_PRE}, {"SK_FIRST_CTN_POST",SkolemCache::SK_FIRST_CTN_POST},
        {"SK_PREFIX",SkolemCache::SK_PREFIX}, {"SK_SUFFIX_REM",SkolemCache::SK_SUFFIX_REM},
        {"RE_FIRST_MATCH_PRE",SkolemCache::RE_FIRST_MATCH_PRE}, {"RE_FIRST_MATCH",SkolemCache::RE_FIRST_MATCH}, {"RE_FIRST_MATCH_POST",SkolemCache::RE_FIRST_MATCH_POST}};
      static const std::map<std::string,cvc5::ProofRule> rules = {
        {"CONCAT_SPLIT",cvc5::ProofRule::CONCAT_SPLIT}, {"CONCAT_CSPLIT",cvc5::ProofRule::CONCAT_CSPLIT},
        {"CONCAT_LPROP",cvc5::ProofRule::CONCAT_LPROP}, {"CONCAT_CPROP",cvc5::ProofRule::CONCAT_CPROP}};
      if (action == "new") {std::string r; in >> r; skolemCaches.emplace_back(new SkolemCache(&nm,r == "r" ? &rr : nullptr)); std::cout << "-\n"; continue;}
      if (action == "isskolem") {size_t k,i; in >> k >> i; std::cout << "su= " << tf(skolemCaches[k]->isSkolem(live[i])) << "\n"; continue;}
      if (action == "flatten") {std::string k; size_t i; in >> k >> i; std::vector<Node> conj; su::flattenOp(kindOf(k),live[i],conj); std::cout << "su="; ids("nodes",conj); std::cout << "\n"; continue;}
      if (action == "decompose") {size_t i; in >> i; std::vector<Node> ss,ls; Node base=su::decomposeSubstrChain(live[i],ss,ls); std::cout << "su= " << base.getId(); ids("starts",ss); ids("lengths",ls); std::cout << "\n"; continue;}
      if (action == "empties") {size_t i; in >> i; auto [all,v]=su::collectEmptyEqs(live[i]); std::cout << "su= " << tf(all); ids("nodes",v); std::cout << "\n"; continue;}
      if (action == "like") {size_t i; in >> i; std::cout << "su= " << tf(su::isConstantLike(live[i])) << "\n"; continue;}
      if (action == "owner") {size_t i; in >> i; std::cout << "p= " << su::getOwnerStringType(live[i]) << "\n"; continue;}
      if (action == "repeat") {size_t i; in >> i; std::cout << "su= amount:" << su::getRepeatAmount(live[i]) << "\n"; continue;}
      if (action == "loop") {size_t i; in >> i; std::cout << "su= min:" << su::getLoopMinOccurrences(live[i]) << " max:" << su::getLoopMaxOccurrences(live[i]) << "\n"; continue;}
      if (action == "overlap") {size_t c,d; std::string rev; in >> c >> d >> rev; std::cout << "su= length:" << su::getSufficientNonEmptyOverlap(live[c],live[d],rev == "1") << "\n"; continue;}
      Node n; std::vector<Node> newSkolems;
      if (action == "cached" || action == "typed" || action == "fun") {
        size_t k,a; std::string id,bs; in >> k >> id >> a >> bs; SkolemCache& sc=*skolemCaches[k];
        bool one=bs == "-"; Node b=one ? Node::null() : live[std::stoul(bs)];
        if (action == "fun") n=one ? sc.mkSkolemFun(&nm,skolemIdOf(id),live[a]) : sc.mkSkolemFun(&nm,skolemIdOf(id),live[a],b);
        else if (action == "cached") n=one ? sc.mkSkolemCached(live[a],skolemIds.at(id),"c") : sc.mkSkolemCached(live[a],b,skolemIds.at(id),"c");
        else n=one ? sc.mkTypedSkolemCached(live[a].getType(),live[a],skolemIds.at(id),"c") : sc.mkTypedSkolemCached(live[a].getType(),live[a],b,skolemIds.at(id),"c");
      }
      else if (action == "fresh") {size_t k; std::string name; in >> k >> name; n=skolemCaches[k]->mkSkolem(name.c_str());}
      else if (action == "and") {std::vector<Node> v; size_t i; while (in >> i) v.push_back(live[i]); n=su::mkAnd(&nm,v);}
      else if (action == "eager") {size_t k,t; uint32_t card; in >> k >> t >> card; n=su::eagerReduce(live[t],skolemCaches[k].get(),card);}
      else if (action == "concat") {size_t k,x,y; std::string rule,rev; in >> k >> rule >> x >> y >> rev; n=su::getConcatConclusion(&nm,live[x],live[y],rules.at(rule),rev == "1",skolemCaches[k].get(),newSkolems);}
      else if (action == "decomp") {size_t k,x,l; std::string rev; in >> k >> x >> l >> rev; n=su::getDecomposeConclusion(&nm,live[x],live[l],rev == "1",skolemCaches[k].get(),newSkolems);}
      else if (action == "ext") {size_t k,a,b; in >> k >> a >> b; n=su::getExtensionalityConclusion(&nm,live[a],live[b],skolemCaches[k].get());}
      else {
        size_t i,j=0; in >> i;
        if (action == "index") n=SkolemCache::mkIndexVar(&nm,live[i]);
        else if (action == "length") n=SkolemCache::mkLengthVar(&nm,live[i]);
        else if (action == "reeq") n=SkolemCache::mkRegExpEqVar(&nm,live[i]);
        else if (action == "component") n=su::getConstantComponent(live[i]);
        else if (action == "lenpos") n=su::lengthPositive(live[i]);
        else {
          in >> j;
          if (action == "prefix") n=su::mkPrefix(live[i],live[j]);
          else if (action == "suffix") n=su::mkSuffix(live[i],live[j]);
          else if (action == "suflen") n=su::mkSuffixOfLen(live[i],live[j]);
          else if (action == "unit") n=su::mkUnit(live[i].getType(),live[j]);
          else if (action == "endpoint") n=su::getConstantEndpoint(live[i],j == 1);
          else if (action == "forall") n=su::mkForallInternal(&nm,live[i],live[j]);
          else if (action == "range") n=su::mkCodeRange(live[i],j);
          else throw std::runtime_error("unknown string utility");
        }
      }
      std::cout << "su= " << n.getId(); ids("new",newSkolems); std::cout << " p= " << n << "\n"; live.push_back(n); continue;
    }
    if (op == "ST") {
      using theory::strings::StringsEntail;
      std::string action; in >> action;
      auto tf=[](bool b) {return b ? "t" : "f";};
      auto ids=[](const char* name,const std::vector<Node>& v) {std::cout << " " << name << ":" << v.size(); for (const Node& n:v) std::cout << " " << n.getId();};
      auto read=[&](size_t n,std::vector<Node>& a,std::vector<Node>& b) {size_t i; while (in >> i) (a.size() < n ? a : b).push_back(live[i]);};
      auto retain=[&](const Node& n) {std::cout << " p= " << n << "\n"; live.push_back(n);};
      StringsEntail& se=*stringsEntail;
      if (action == "component") {
        std::string ext,rem; int dir; size_t n; in >> ext >> rem >> dir >> n;
        std::vector<Node> n1,n2,nb,ne; read(n,n1,n2);
        int r=ext == "ext" ? se.componentContainsExt(n1,n2,nb,ne,rem == "rem",dir) : se.componentContains(n1,n2,nb,ne,rem == "rem",dir);
        std::cout << "st= at:" << r; ids("n1",n1); ids("nb",nb); ids("ne",ne); std::cout << "\n"; continue;
      }
      if (action == "endpoints" || action == "endpoints-pinned") {
        int dir; size_t n; in >> dir >> n;
        std::vector<Node> n1,n2,nb,ne; read(n,n1,n2);
        bool r=action == "endpoints" ? StringsEntail::stripConstantEndpoints(n1,n2,nb,ne,dir)
                                     : theory::strings::StringsEntailPinned::stripConstantEndpoints(n1,n2,nb,ne,dir);
        std::cout << "st= " << tf(r); ids("n1",n1); ids("nb",nb); ids("ne",ne); std::cout << "\n"; continue;
      }
      if (action == "strip") {
        int dir; std::string strict; size_t n; in >> dir >> strict >> n;
        std::vector<Node> n1,nr,last; read(n,n1,last); Node curr=last[0];
        bool r=se.stripSymbolicLength(n1,nr,dir,curr,strict == "strict");
        std::cout << "st= " << tf(r) << " " << curr.getId(); ids("n1",n1); ids("nr",nr); retain(curr); continue;
      }
      if (action == "list") {
        std::vector<Node> c,l; read(1,c,l); int first=0,last=0;
        bool r=StringsEntail::canConstantContainList(c[0],l,first,last);
        std::cout << "st= " << tf(r) << " first:" << first << " last:" << last << "\n"; continue;
      }
      size_t i,j=0; std::string flag; in >> i;
      if (action == "nonempty") {std::cout << "st= " << tf(se.checkNonEmpty(live[i])) << "\n"; continue;}
      if (action == "lengthone") {std::cout << "st= " << tf(se.checkLengthOne(live[i])) << tf(se.checkLengthOne(live[i],true)) << "\n"; continue;}
      Node n; std::vector<Node> ch1,ch2,ch3;
      if (action == "substr") {
        theory::strings::Rewrite rule=theory::strings::Rewrite::NONE;
        n=se.rewriteViaMacroSubstrStripSymLength(live[i],rule,ch1,ch2);
        std::cout << "st= " << n.getId() << " rule:" << rule; ids("ch1",ch1); ids("ch2",ch2);
      }
      else if (action == "stripendpoints") {n=strings->rewriteViaMacroStrStripEndpoints(live[i],ch1,ch2,ch3); std::cout << "st= " << n.getId(); ids("nb",ch1); ids("nrem",ch2); ids("ne",ch3);}
      else if (action == "constelim") {Node conflict; n=strings->rewriteViaMacroReInterUnionConstElim(live[i],conflict); std::cout << "st= " << n.getId() << " " << conflict.getId();}
      else if (action == "indexofsym") {in >> flag; n=strings->rewriteViaMacroStrIndexofStripSymLength(live[i],ch1,ch2,flag == "ctn"); std::cout << "st= " << n.getId(); ids("ch1",ch1); ids("ch2",ch2);}
      else if (action == "indexofconst") {in >> flag; n=strings->rewriteViaMacroStrIndexofStripConstPrefix(live[i],flag == "ctn"); std::cout << "st= " << n.getId();}
      else {
        if (action == "empty") n=se.getStringOrEmpty(live[i]);
        else if (action == "homogeneous") n=StringsEntail::checkHomogeneousString(live[i]);
        else if (action == "eqext") n=strings->rewriteEqualityExt(live[i]);
        else if (action == "lengthpreserve") n=strings->lengthPreserveRewrite(live[i]);
        else if (action == "indexofprefix") n=strings->rewriteIndexofNormPrefix(live[i]);
        else {
          in >> j;
          if (action == "multiset") {std::cout << "st= " << tf(StringsEntail::checkMultisetSubset(live[i],live[j])) << "\n"; continue;}
          // only constant regular expressions may be matched, as cvc5's callers check
          if (action == "match" && !theory::strings::RegExpEntail::isConstRegExp(live[j])) {std::cout << "st= nonconstant\n"; continue;}
          if (action == "match") {auto m=strings->firstMatch(live[i],live[j]); std::cout << "st= from:" << m.first << " to:" << m.second << "\n"; continue;}
          if (action == "contains") n=se.checkContains(live[i],live[j]);
          else if (action == "infer") n=se.inferEqsFromContains(live[i],live[j]);
          else if (action == "suffix") n=strings->mkSuffixFrom(live[i],live[j]);
          else throw std::runtime_error("unknown string rewriter operation");
        }
        std::cout << "st= " << n.getId();
      }
      retain(n); continue;
    }
    if (op == "SR") {
      using theory::strings::RegExpEntail;
      std::string action; in >> action;
      auto tf=[](bool b) {return b ? "t" : "f";};
      if (action == "new") {regexpEntails.emplace_back(new RegExpEntail(&nm,nullptr)); std::cout << "-\n"; continue;}
      if (action == "lower" || action == "upper" || action == "general") {
        std::string engine; size_t i; in >> engine >> i;
        std::unique_ptr<RegExpEntail> fresh;
        if (engine == "r") fresh.reset(new RegExpEntail(&nm,&rr));
        RegExpEntail* re=fresh ? fresh.get() : regexpEntails[std::stoul(engine)].get();
        Node n=action == "general" ? re->getGeneralizedConstRegExp(live[i]) : re->getConstantBoundLengthForRegexp(live[i],action == "lower");
        std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);
      }
      else if (action == "consume") {
        std::string dir; size_t n,i; in >> dir >> n;
        std::vector<Node> mchildren,children;
        while (in >> i) (mchildren.size() < n ? mchildren : children).push_back(live[i]);
        Node result=dir == "-" ? RegExpEntail::simpleRegexpConsume(&nm,mchildren,children) : RegExpEntail::simpleRegexpConsume(&nm,mchildren,children,std::stoi(dir));
        std::cout << "sr= " << result.getId() << " strings:" << mchildren.size();
        for (const Node& c:mchildren) std::cout << " " << c.getId();
        std::cout << " regexps:" << children.size();
        for (const Node& c:children) std::cout << " " << c.getId();
        std::cout << " p= " << result;
        for (const Node& c:mchildren) std::cout << " " << c;
        std::cout << " in";
        for (const Node& c:children) std::cout << " " << c;
        std::cout << "\n";
      }
      else if (action == "const") {size_t i; in >> i; std::cout << "sr= " << tf(RegExpEntail::isConstRegExp(live[i])) << "\n";}
      else if (action == "epsilon") {size_t i; in >> i; std::cout << "sr= " << tf(RegExpEntail::hasEpsilonNode(live[i])) << "\n";}
      else if (action == "fixed") {size_t i; in >> i; Node n=RegExpEntail::getFixedLengthForRegexp(live[i]); std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);}
      else if (action == "nullable") {std::string init; size_t i; in >> init >> i; bool res=init == "1"; bool ok=RegExpEntail::isNullable(live[i],res); std::cout << "sr= known:" << tf(ok) << " res:" << tf(res) << "\n";}
      else if (action == "member") {size_t s,i; in >> s >> i; String str=live[s].getConst<String>(); std::cout << "sr= " << tf(RegExpEntail::testConstStringInRegExp(str,live[i])) << "\n";}
      else if (action == "includes") {size_t i,j; in >> i >> j; std::cout << "sr= " << tf(RegExpEntail::regExpIncludes(live[i],live[j])) << "\n";}
      else if (action == "pinned") {size_t i,j; in >> i >> j; std::cout << "sr= " << tf(theory::strings::RegExpEntailPinned::regExpIncludes(live[i],live[j])) << "\n";}
      else if (action == "cached") {
        std::map<std::pair<Node,Node>,bool> cache; size_t i,j; std::cout << "sr=";
        while (in >> i >> j) std::cout << " " << tf(RegExpEntail::regExpIncludes(live[i],live[j],cache));
        std::cout << " len:" << cache.size() << "\n";
      }
      else throw std::runtime_error("unknown regular expression action");
      continue;
    }
    if (op == "SE") {
      using theory::strings::ArithEntail;
      std::string action,engine; in >> action >> engine;
      auto tf=[](bool b) {return b ? "t" : "f";};
      if (action == "new") {arithEntails.emplace_back(new ArithEntail(&nm,nullptr,engine == "1")); std::cout << "-\n"; continue;}
      if (action == "drop") {arithEntails[std::stoul(engine)].reset(); std::cout << "-\n"; continue;}
      std::unique_ptr<ArithEntail> fresh;
      ArithEntail* ae;
      if (engine[0] == 'r') {fresh.reset(new ArithEntail(&nm,&rr,engine == "r1")); ae=fresh.get();}
      else ae=arithEntails[std::stoul(engine)].get();
      size_t i; in >> i; Node a=live[i];
      if (action == "safeguard") {Node result=arith->rewriteViaRule(cvc5::ProofRewriteRule::ARITH_STRING_PRED_SAFE_APPROX,a); std::cout << "seguard= null:" << tf(result.isNull()) << " nullchild:" << tf(!result.isNull() && result[0].isNull()) << "\n";}
      else if (action == "simple") std::cout << "se= " << tf(ArithEntail::checkSimple(a)) << "\n";
      else if (action == "eq") {size_t j; in >> j; std::cout << "se= " << tf(ae->checkEq(a,live[j])) << "\n";}
      else if (action == "check") {size_t j; std::string strict,simple; in >> j >> strict >> simple; std::cout << "se= " << tf(ae->check(a,live[j],strict == "1",simple == "1")) << "\n";}
      else if (action == "check0") {std::string strict,simple; in >> strict >> simple; std::cout << "se= " << tf(ae->check(a,strict == "1",simple == "1")) << "\n";}
      else if (action == "eqassume") {size_t j; std::string strict; in >> j >> strict; std::cout << "se= " << tf(ae->checkWithEqAssumption(a,live[j],strict == "1")) << "\n";}
      else if (action == "assume") {size_t j,k; std::string strict; in >> j >> k >> strict; std::cout << "se= " << tf(ae->checkWithAssumption(a,live[j],live[k],strict == "1")) << "\n";}
      else if (action == "assumptions") {size_t j,k; std::string strict; in >> j >> strict; std::vector<Node> assumptions; while(in >> k) assumptions.push_back(live[k]); std::cout << "se= " << tf(ae->checkWithAssumptions(assumptions,a,live[j],strict == "1")) << "\n";}
      else if (action == "zeros") {size_t j; std::vector<Node> ys,zeros; while(in >> j) ys.push_back(live[j]); bool result=ae->inferZerosInSumGeq(a,ys,zeros); std::cout << "se= " << tf(result) << " kept:" << ys.size(); for (const Node& n:ys) std::cout << " " << n.getId(); std::cout << " removed:" << zeros.size(); for (const Node& n:zeros) std::cout << " " << n.getId(); std::cout << "\n";}
      else if (action == "predexp") {size_t j; std::string simple; in >> j >> simple; Node exp=live[j]; Node result=ae->rewritePredViaEntailment(a,exp,simple == "1"); std::cout << "se= " << result.getId() << " " << exp.getId() << " p= " << result << " | " << exp << "\n"; live.push_back(result); live.push_back(exp);}
      else {Node n; std::string flag; in >> flag;
        if (action == "arith") n=ae->rewriteArith(a);
        else if (action == "length") n=ae->rewriteLengthIntro(a);
        else if (action == "geq") n=ae->normalizeGeq(a);
        else if (action == "bound") n=ae->getConstantBound(a,flag != "0");
        else if (action == "lengthbound") n=ae->getConstantBoundLength(a,flag != "0");
        else if (action == "approx") n=ae->findApprox(a,flag == "1");
        else if (action == "pred") n=ae->rewritePredViaEntailment(a,flag == "1");
        else throw std::runtime_error("unknown entailment action");
        std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);
      }
      continue;
    }
    if (op == "SA") {
      using theory::arith::ArithSubs;
      std::string action; in >> action;
      auto tf=[](bool b) {return b ? "t" : "f";};
      if (action == "new") {arithSubstitutions.emplace_back(); std::cout << "-\n";}
      else if (action == "clear") {size_t s; in >> s; arithSubstitutions[s].clear(); std::cout << "-\n";}
      else if (action == "add" || action == "baseadd") {size_t s,v,r; in >> s >> v >> r; if (action == "add") arithSubstitutions[s].addArith(live[v],live[r]); else arithSubstitutions[s].add(live[v],live[r]); std::cout << "-\n";}
      else if (action == "state") {size_t s; in >> s; const auto& sub=arithSubstitutions[s]; std::cout << "sa= len:" << sub.size(); for (size_t i=0;i<sub.size();i++) std::cout << " " << sub.d_vars[i].getId() << " " << sub.d_subs[i].getId(); std::cout << "\n";}
      else if (action == "traverse") {size_t i; std::string flag; in >> i >> flag; std::cout << "sa= " << tf(flag == "-" ? ArithSubs::shouldTraverse(live[i]) : ArithSubs::shouldTraverse(live[i],flag == "1")) << "\n";}
      else if (action == "has") {size_t i,t; std::string flag; in >> i >> t >> flag; std::cout << "sa= " << tf(flag == "-" ? ArithSubs::hasArithSubterm(live[i],live[t]) : ArithSubs::hasArithSubterm(live[i],live[t],flag == "1")) << "\n";}
      else if (action == "context") {size_t i,index; uint32_t val; std::string flag; in >> i >> flag >> val >> index; theory::arith::ArithSubsTermContext ctx(flag != "0"); std::cout << "sa= init:" << ctx.initialValue() << " child:" << ctx.computeValue(live[i],val,index) << " op:" << ctx.computeValueOp(live[i],val) << "\n";}
      else {size_t s,i; in >> s >> i; Node n; if (action == "baseapply") n=arithSubstitutions[s].apply(live[i]); else {std::string flag; in >> flag; n=flag == "-" ? arithSubstitutions[s].applyArith(live[i]) : arithSubstitutions[s].applyArith(live[i],flag == "1");} std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);}
      continue;
    }
    if (op == "SS") {
      std::string action; in >> action;
      auto tf=[](bool b) {return b ? "t" : "f";};
      if (action == "new") {substitutions.emplace_back(new Subs()); std::cout << "-\n"; continue;}
      size_t si; in >> si;
      if (action == "drop") {substitutions[si].reset(); std::cout << "-\n"; continue;}
      Subs& s = *substitutions[si];
      if (action == "add" || action == "null") {size_t v; in >> v; if (action == "null") s.add(live[v],Node::null()); else {std::string r; in >> r; if (r == "-") s.add(live[v]); else s.add(live[v],live[std::stoull(r)]);} std::cout << "-\n";}
      else if (action == "fresh" || action == "pairs") {std::vector<Node> vs,rs; size_t i,j; while (in >> i) {vs.push_back(live[i]); if (action == "pairs") {in >> j; rs.push_back(live[j]);}} if (action == "fresh") s.add(vs); else s.add(vs,rs); std::cout << "-\n";}
      else if (action == "eq") {size_t i; in >> i; s.addEquality(live[i]); std::cout << "-\n";}
      else if (action == "append" || action == "range" || action == "rrange") {size_t t; in >> t; if (action == "append") s.append(*substitutions[t]); else if (action == "range") s.applyToRange(*substitutions[t]); else s.rapplyToRange(*substitutions[t]); std::cout << "-\n";}
      else if (action == "clear") {s.clear(); std::cout << "-\n";}
      else if (action == "contains") {size_t i; in >> i; std::cout << "ss= " << tf(s.contains(live[i])) << "\n";}
      else if (action == "state") {std::cout << "ss= empty:" << tf(s.empty()) << " len:" << s.size(); for (size_t i=0;i<s.size();i++) std::cout << " " << s.d_vars[i].getId() << " " << s.d_subs[i].getId(); std::cout << "\n";}
      else if (action == "map") {auto m=s.toMap(); std::cout << "ss= len:" << m.size(); for (const auto& [v,r] : m) std::cout << " " << v.getId() << " " << r.getId(); std::cout << "\n";}
      else if (action == "print") {std::ostringstream ss; ss << s; std::cout << "p= " << ss.str() << "\n";}
      else {size_t i; in >> i; Node n;
        if (action == "get") n=s.getSubs(live[i]);
        else if (action == "find") {auto r=s.find(live[i]); std::cout << "ss= found:" << tf(r.has_value()) << " "; n=r.value_or(Node::null());}
        else if (action == "apply") n=s.apply(live[i]);
        else if (action == "reverse") n=s.rapply(live[i]);
        else if (action == "equality") n=s.getEquality(i);
        else throw std::runtime_error("unknown substitution command");
        std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);
      }
      continue;
    }
    if (op == "SM") {
      std::string action; in >> action;
      auto tf=[](bool b) {return b ? "t" : "f";};
      if (action == "new") {int c; in >> c; substitutionMaps.emplace_back(new theory::SubstitutionMap(c ? &smContext : nullptr)); std::cout << "-\n"; continue;}
      if (action == "push") {smContext.push(); std::cout << "-\n"; continue;}
      if (action == "pop") {smContext.pop(); std::cout << "-\n"; continue;}
      size_t mi; in >> mi;
      theory::SubstitutionMap& m = *substitutionMaps[mi];
      if (action == "add") {size_t x,t; int inv; in >> x >> t >> inv; m.addSubstitution(live[x],live[t],inv!=0); std::cout << "-\n";}
      else if (action == "merge") {size_t src; int inv; in >> src >> inv; m.addSubstitutions(*substitutionMaps[src],inv!=0); std::cout << "-\n";}
      else if (action == "state") {std::cout << "sm= size:" << m.size() << " empty:" << tf(m.empty()); for (auto it=m.begin(); it!=m.end(); ++it) std::cout << " " << (*it).first.getId() << " " << (*it).second.getId(); std::cout << "\n";}
      else if (action == "subs") {auto subs=m.getSubstitutions(); std::map<uint64_t,uint64_t> sorted; for (const auto& [k,v] : subs) sorted[k.getId()]=v.getId(); std::cout << "sm= len:" << sorted.size(); for (const auto& [k,v] : sorted) std::cout << " " << k << " " << v; std::cout << "\n";}
      else if (action == "has") {size_t x; in >> x; std::cout << "sm= " << tf(m.hasSubstitution(live[x])) << "\n";}
      else {Node n;
        if (action == "get") {size_t x; in >> x; n=m.getSubstitution(live[x]);}
        else if (action == "apply") {size_t x; int rw; in >> x >> rw; n=m.apply(live[x],rw ? &rr : nullptr);}
        else if (action == "formula") n=m.toFormula(&nm);
        else throw std::runtime_error("unknown substitution map command");
        std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);
      }
      continue;
    }
    if (op == "AC") {
      std::string action; in >> action;
      auto tf = [](bool b) { return b ? "t" : "f"; };
      if (action == "pred") { std::string k; in >> k; std::cout << "ac= assoc:" << tf(expr::isAssoc(kindOf(k))) << " aci:" << tf(expr::isAssocCommIdem(kindOf(k))) << "\n"; }
      else if (action == "same") { size_t a,b; in >> a >> b; std::cout << "ac= " << tf(expr::isACINorm(live[a],live[b])) << "\n"; }
      else if (action == "absorb") { size_t i; in >> i; Node zero = expr::getZeroElement(&nm,live[i].getKind(),live[i].getType()); std::cout << "ac= " << tf(expr::isAbsorb(live[i],zero)) << "\n"; }
      else { Node n;
        if (action == "norm") { size_t i; in >> i; n = expr::getACINormalForm(live[i]); }
        else { std::string k,t; in >> k >> t; n = action == "identity" ? expr::getNullTerminator(&nm,kindOf(k),sortOf(nm,t)) : expr::getZeroElement(&nm,kindOf(k),sortOf(nm,t)); }
        std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);
      }
      continue;
    }
    if (op == "AF") {
      std::string action; size_t i; in >> action >> i;
      std::vector<Kind> kinds; std::string k; while (in >> k) kinds.push_back(kindOf(k));
      // The reference templates need compile-time arities; the script covers
      // default, singleton and the two multi-kind sequences used by arithmetic.
      auto run = [&](auto... ks) {
        if (action == "can") { std::cout << "af= " << (expr::algorithm::canFlatten(live[i],ks...) ? "t" : "f") << "\n"; }
        else if (action == "node") { Node n = expr::algorithm::flatten(&nm,live[i],ks...); std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n); }
        else if (action == "flat") { std::vector<TNode> children; expr::algorithm::flatten(live[i],children,ks...); std::cout << "af= len:" << children.size(); for (TNode c : children) std::cout << " " << c.getId(); std::cout << "\n"; }
        else { std::vector<std::pair<TNode,Rational>> children; bool ok = theory::arith::flattenAndCollectSum(live[i],children,ks...); std::cout << "af= ok:" << (ok ? "t" : "f") << " len:" << children.size(); for (const auto& [n,c] : children) std::cout << " " << n.getId() << " c:" << c; std::cout << "\n"; }
      };
      if (kinds.empty()) run();
      else if (kinds.size() == 1) run(kinds[0]);
      else if (kinds.size() == 2) run(kinds[0],kinds[1]);
      else if (kinds.size() == 3) run(kinds[0],kinds[1],kinds[2]);
      else throw std::runtime_error("unsupported flatten kind arity");
      continue;
    }
    if (op == "AX") { std::string mode; size_t i; in >> mode >> i; Node n = mode == "eq" ? arith->rewriteEqualityExt(live[i]) : arith->rewriteIneqToBv(live[i]); std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n); continue; }
    if (op == "AR")
    {
      namespace ar = theory::arith::rewriter;
      std::string action; in >> action;
      auto tf = [](bool b) { return b ? "t" : "f"; };
      if (action == "eval" || action == "reflexive") {
        std::string k; size_t a,b; in >> k >> a >> b;
        auto result = action == "eval" ? ar::tryEvaluateRelation(kindOf(k),live[a],live[b]) : ar::tryEvaluateRelationReflexive(kindOf(k),live[a],live[b]);
        std::cout << "ar= eval:" << (result ? tf(*result) : "none") << "\n"; continue;
      }
      if (action == "decompose" || action == "decompose-default" || action == "decompose-rel") {
        size_t s; in >> s; bool negated = false;
        std::pair<Node,Node> nodes;
        if (action == "decompose-rel") { size_t b; in >> b; nodes = ar::decomposeRelation(&nm,live[s],live[b]); }
        else { ar::Sum sum = sums[s];
          if (action == "decompose-default") { nodes = ar::decomposeSum(&nm,std::move(sum)); }
          else { bool follow; in >> follow >> negated; nodes = ar::decomposeSum(&nm,std::move(sum),negated,follow); }
        }
        std::cout << "ar= neg:" << tf(negated) << " " << nodes.first.getId() << " " << nodes.second.getId() << " p= " << nodes.first << " | " << nodes.second << "\n";
        live.push_back(nodes.first); live.push_back(nodes.second); continue;
      }
      bool negated = false; Node n;
      if (action == "build") { std::string k; size_t a,b; in >> k >> a >> b >> negated; n = ar::buildRelation(kindOf(k),live[a],live[b],negated); }
      else if (action == "integer" || action == "real") { size_t s; std::string k; in >> s >> k; ar::Sum sum = sums[s]; n = action == "integer" ? ar::buildIntegerInequality(&nm,std::move(sum),kindOf(k)) : ar::buildRealInequality(&nm,std::move(sum),kindOf(k)); }
      else if (action == "normalize") { size_t i; std::string flag; in >> i >> flag; negated = flag == "1"; n = ar::normalizeEquality(&nm,live[i],flag == "-" ? nullptr : &negated); }
      else throw std::runtime_error("unknown arithmetic atom helper");
      std::cout << "ar= neg:" << tf(negated) << " " << n.getId() << " p= " << n << "\n"; live.push_back(n); continue;
    }
    if (op == "AA")
    {
      namespace aa = theory::arith::rewriter;
      std::string action; in >> action;
      if (action == "new") { sums.emplace_back(); std::cout << "-\n"; }
      else if (action == "clear") { size_t s; in >> s; sums[s].clear(); std::cout << "-\n"; }
      else if (action == "add" || action == "nomixed" || action == "monomial") {
        size_t s,i; in >> s >> i;
        if (action == "monomial") {
          size_t c; in >> c; RealAlgebraicNumber coeff(live[c].getConst<Rational>());
          aa::addMonomialToSum(sums[s],live[i],coeff);
          std::cout << "aa= c:" << coeff;
        } else {
          bool negate; in >> negate;
          if (action == "add") aa::addToSum(sums[s],live[i],negate);
          else aa::addToSumNoMixed(sums[s],live[i],negate);
          std::cout << "aa=";
        }
        std::cout << " len:" << sums[s].size();
        for (const auto& [n,c] : sums[s]) std::cout << " " << n.getId() << " c:" << c;
        std::cout << "\n";
      }
      else if (action == "integral") { size_t s; in >> s; std::cout << "aa= " << (aa::isIntegral(sums[s]) ? "t" : "f") << "\n"; }
      else if (action == "print") { size_t s; in >> s; std::ostringstream ss; aa::operator<<(ss,sums[s]); std::cout << "p= " << ss.str() << "\n"; }
      else {
        Node n;
        if (action == "collect") { size_t s; in >> s; n = aa::collectSum(&nm,sums[s]); }
        else if (action == "distribute") { std::vector<TNode> factors; size_t i; while (in >> i) factors.push_back(live[i]); n = aa::distributeMultiplication(&nm,factors); }
        else throw std::runtime_error("unknown arithmetic sum helper");
        std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);
      }
      continue;
    }
    if (op == "AN")
    {
      namespace an = theory::arith::rewriter;
      std::string action; in >> action;
      if (action == "atom") { size_t i; in >> i; std::cout << "an= " << (an::isAtom(live[i]) ? "t" : "f") << "\n"; continue; }
      Node n;
      if (action == "bool") { bool b; in >> b; n = an::mkConst(&nm,b); }
      else if (action == "int") { std::string i; in >> i; n = an::mkConst(&nm,Integer(i)); }
      else if (action == "rational" || action == "ran")
      {
        size_t i; in >> i;
        if (action == "rational") n = an::mkConst(&nm,live[i].getConst<Rational>());
        else n = an::mkConst(&nm,RealAlgebraicNumber(live[i].getConst<Rational>()));
      }
      else if (action == "zero" || action == "nonlinear")
      {
        std::vector<Node> ns; size_t i; while (in >> i) ns.push_back(live[i]);
        if (action == "zero") n = an::getZeroChild(ns).value_or(TNode::null());
        else n = an::mkNonlinearMult(&nm,ns);
      }
      else if (action == "mult" || action == "multran" || action == "multvec")
      {
        size_t c; in >> c;
        if (action == "multvec") {
          std::vector<Node> ns; size_t i; while (in >> i) ns.push_back(live[i]);
          n = an::mkMultTerm(&nm,RealAlgebraicNumber(live[c].getConst<Rational>()),std::move(ns));
        } else { size_t m; in >> m;
          if (action == "mult") n = an::mkMultTerm(live[c].getConst<Rational>(),live[m]);
          else n = an::mkMultTerm(RealAlgebraicNumber(live[c].getConst<Rational>()),live[m]);
        }
      }
      else if (action == "maybe") { std::string t; size_t i; in >> t >> i; n = an::maybeEnsureReal(sortOf(nm,t),live[i]); }
      else { size_t i; in >> i;
        if (action == "remove") n = an::removeToReal(live[i]);
        else if (action == "ensure") n = an::ensureReal(live[i]);
        else if (action == "zeron") n = an::getZeroChild(live[i]).value_or(TNode::null());
        else throw std::runtime_error("unknown arithmetic node helper");
      }
      std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n); continue;
    }
    if (op == "AO")
    {
      std::string action; in >> action;
      auto compare = [&](const Node& a,const Node& b) {
        return action == "leaf" || action == "sortleaf"
            ? theory::arith::rewriter::LeafNodeComparator()(a,b)
            : theory::arith::rewriter::TermComparator()(a,b);
      };
      if (action.rfind("sort",0) == 0)
      {
        std::vector<Node> ns; size_t i; while (in >> i) ns.push_back(live[i]);
        std::sort(ns.begin(),ns.end(),compare);
        std::cout << "ao= len:" << ns.size();
        for (const Node& n : ns) std::cout << " " << n.getId();
        std::cout << "\n";
      }
      else { size_t a,b; in >> a >> b; std::cout << "ao= " << (compare(live[a],live[b]) ? "t" : "f") << "\n"; }
      continue;
    }
    if (op == "AS")
    {
      using theory::ArithMSum;
      std::string action; in >> action;
      auto tf = [](bool b) { return b ? "t" : "f"; };
      if (action == "new") { msums.emplace_back(); std::cout << "-\n"; }
      else if (action == "clear") { size_t m; in >> m; msums[m].clear(); std::cout << "-\n"; }
      else if (action == "mono" || action == "sum" || action == "lit")
      {
        size_t m,i; in >> m >> i;
        bool ok = action == "mono" ? ArithMSum::getMonomial(live[i],msums[m]) : action == "sum" ? ArithMSum::getMonomialSum(live[i],msums[m]) : ArithMSum::getMonomialSumLit(live[i],msums[m]);
        std::cout << "as= ok:" << tf(ok) << " len:" << msums[m].size();
        for (auto& [v,c] : msums[m]) std::cout << " " << v.getId() << " " << c.getId();
        std::cout << "\n";
      }
      else if (action == "split")
      {
        size_t i,ci,vi; in >> i >> ci >> vi;
        Node c = live[ci], v = live[vi];
        bool ok = ArithMSum::getMonomial(live[i],c,v);
        std::cout << "as= ok:" << tf(ok) << " " << c.getId() << " " << v.getId() << "\n";
      }
      else if (action == "isolate" || action == "decompose")
      {
        size_t m,v,ci,ri; std::string k; in >> m >> v >> k >> ci >> ri;
        Node c = live[ci], val = live[ri];
        int status = action == "isolate" ? ArithMSum::isolate(live[v],msums[m],c,val,kindOf(k)) : ArithMSum::decompose(live[m],live[v],c,val);
        std::cout << "as= res:" << status << " " << c.getId() << " " << val.getId() << " p= " << c << " | " << val << "\n";
        live.push_back(c); live.push_back(val);
      }
      else if (action == "literal" || action == "mixed")
      {
        size_t m,v,initial; std::string k; bool doCoeff; in >> m >> v >> k >> doCoeff >> initial;
        Node veq = live[initial];
        // "mixed" is what cvc5 does at the pin
        int status = action == "mixed" ? theory::ArithMSumPinned::isolate(live[v],msums[m],veq,kindOf(k),doCoeff) : ArithMSum::isolate(live[v],msums[m],veq,kindOf(k),doCoeff);
        if (action == "mixed")
          std::cout << "asguard= res:" << status << " floor:" << tf(status != 0 && veq.getKind() == Kind::EQUAL && veq[1].getKind() == Kind::TO_INTEGER) << "\n";
        else { std::cout << "as= res:" << status << " " << veq.getId() << " p= " << veq << "\n"; live.push_back(veq); }
      }
      else
      {
        Node n;
        if (action == "build") { size_t m; in >> m; n = ArithMSum::mkNode(&nm,msums[m]); }
        else if (action == "coeff") { std::string c; size_t v; in >> c >> v; n = ArithMSum::mkCoeffTerm(c == "-" ? Node::null() : live[std::stoull(c)], live[v]); }
        else if (action == "cast") { size_t i; in >> i; n = theory::arith::castToReal(&nm,live[i]); }
        else if (action == "solve") { size_t i,v; in >> i >> v; n = ArithMSum::solveEqualityFor(live[i],live[v]); }
        else { std::cerr << "unknown monomial-sum action " << action << "\n"; return 2; }
        std::cout << "cv= " << n.getId() << " p= " << n << "\n"; live.push_back(n);
      }
      continue;
    }
    if (op == "PN")
    {
      using theory::arith::PolyNorm;
      std::string action;
      size_t i;
      in >> action >> i;
      auto tf = [](bool b) { return b ? "t" : "f"; };
      if (action == "make")
      {
        polys.push_back(PolyNorm::mkPolyNorm(live[i]));
        std::cout << "-\n";
      }
      else if (action == "raw" || action == "get" || action == "node" || action == "premise")
      {
        Node n;
        if (action == "raw") n = PolyNorm::mkPolyNorm(live[i]).toNode(live[i].getType());
        else if (action == "get") n = PolyNorm::getPolyNorm(live[i]);
        else if (action == "node") { std::string sort; in >> sort; n = polys[i].toNode(sortOf(nm, sort)); }
        else
        {
          size_t j; in >> j;
          Rational ca(7), cb(11);
          if (PolyNorm::isArithPolyNormRel(live[i], live[j], ca, cb))
            n = PolyNorm::getArithPolyNormRelPremise(live[i], live[j], ca, cb);
        }
        std::cout << "cv= " << n.getId() << " p= " << n.toString() << "\n";
        live.push_back(n);
      }
      else if (action == "equal" || action == "rel")
      {
        size_t j; in >> j;
        if (action == "equal") std::cout << "pn= equal:" << tf(PolyNorm::isArithPolyNorm(live[i], live[j])) << "\n";
        else
        {
          Rational ca(7), cb(11);
          bool r = PolyNorm::isArithPolyNormRel(live[i], live[j], ca, cb);
          std::cout << "pn= rel:" << tf(r) << " ca:" << ca << " cb:" << cb << "\n";
        }
      }
      else if (action == "check")
      {
        size_t j; in >> j;
        Rational c(7), ratio(11);
        bool constant = polys[i].isConstant(c);
        bool equalMod = polys[i].isEqualMod(polys[j], ratio);
        std::cout << "pn= empty:" << tf(polys[i].empty()) << " equal:" << tf(polys[i].isEqual(polys[j]))
                  << " constant:" << tf(constant) << ":" << c << " equalMod:" << tf(equalMod) << ":" << ratio << "\n";
      }
      else if (action == "add" || action == "sub" || action == "mul")
      {
        size_t j; in >> j;
        PolyNorm p = polys[j];
        if (action == "add") polys[i].add(p);
        else if (action == "sub") polys[i].subtract(p);
        else polys[i].multiply(p);
        std::cout << "-\n";
      }
      else if (action == "mono" || action == "multmono")
      {
        std::string x, c; in >> x >> c;
        Node v = x == "-" ? Node::null() : live[std::stoull(x)];
        Rational coeff(c);
        if (action == "mono") { bool neg; in >> neg; polys[i].addMonomial(v, coeff, neg); }
        else polys[i].multiplyMonomial(v, coeff);
        std::cout << "-\n";
      }
      else if (action == "scale" || action == "mod")
      {
        std::string c; in >> c;
        if (action == "scale") polys[i].mulCoeffs(Rational(c));
        else polys[i].modCoeffs(Rational(c));
        std::cout << "-\n";
      }
      else if (action == "clear") { polys[i].clear(); std::cout << "-\n"; }
      else { std::cerr << "unknown polynomial action " << action << "\n"; return 2; }
      continue;
    }
    if (op == "BA" || op == "BR" || op == "BC" || op == "BL")
    {
      Node n;
      if (op == "BL") { size_t i; in >> i; n = bvLinear(live[i]); }
      else
      {
        std::string rule, k;
        int checked = 1;
        size_t i;
        Kind kind = Kind::UNDEFINED_KIND;
        in >> rule;
        if (op == "BR") in >> checked;
        if (op == "BC") { in >> k; kind = kindOf(k); }
        in >> i;
        auto result = bvRule(rule, op, checked != 0, kind, live[i]);
        if (op == "BA") { std::cout << "ba= " << (result.first ? "t" : "f") << "\n"; continue; }
        n = result.second;
      }
      std::cout << "cv= " << n.getId() << " p= " << n << "\n";
      live.push_back(n);
      continue;
    }
    if (op == "HM")
    {
      resourceOp(in, resourceCases);
      continue;
    }
    if (op == "HS")
    {
      std::stringstream statistics;
      statistics << registry;
      std::string text = statistics.str();
      std::replace(text.begin(), text.end(), '\n', ';');
      std::cout << "hs= " << text << "\n";
      continue;
    }
    if (op == "RI")
    {
      if (!builtin) builtin.reset(new theory::builtin::TheoryBuiltinRewriter(&nm));
      if (!boolean) boolean.reset(new theory::booleans::TheoryBoolRewriter(&nm));
      for (uint32_t i = 0; i < theory::THEORY_LAST; i++)
        rr.registerTheoryRewriter(static_cast<theory::TheoryId>(i), builtin.get());
      rr.registerTheoryRewriter(theory::THEORY_BOOL, boolean.get());
      std::string mode;
      if (in >> mode && (mode == "uf" || mode == "bv" || mode == "arith" || mode == "strings" || mode == "arrays" || mode == "sets" || mode == "datatypes" || mode == "quantifiers"))
      {
        if (!uf) uf.reset(new theory::uf::TheoryUfRewriter(&nm));
        rr.registerTheoryRewriter(theory::THEORY_UF, uf.get());
      }
      if (mode == "bv" || mode == "arith" || mode == "strings" || mode == "arrays" || mode == "sets" || mode == "datatypes" || mode == "quantifiers")
      {
        if (!bv) bv.reset(new theory::bv::TheoryBVRewriter(&nm));
        rr.registerTheoryRewriter(theory::THEORY_BV, bv.get());
      }
      if (mode == "arith" || mode == "strings" || mode == "arrays" || mode == "sets" || mode == "datatypes" || mode == "quantifiers") {
        if (!arith) { arithEnv.reset(new Env(&nm,nullptr)); opElim.reset(new theory::arith::OperatorElim(*arithEnv)); arith.reset(new theory::arith::ArithRewriter(&nm,*opElim,false)); }
        rr.registerTheoryRewriter(theory::THEORY_ARITH,arith.get());
      }
      if (mode == "strings" || mode == "arrays" || mode == "sets" || mode == "datatypes" || mode == "quantifiers") {
        // as TheoryStrings makes them in safe mode, without strings-rec-arith-approx
        if (!strings) {
          stringsArithEntail.reset(new theory::strings::ArithEntail(&nm,nullptr,false));
          stringsEntail.reset(new theory::strings::StringsEntail(&rr,*stringsArithEntail));
          stringsStatistics.reset(new theory::strings::SequencesStatistics(registry));
          strings.reset(new theory::strings::StringsRewriter(&nm,*stringsArithEntail,*stringsEntail,&stringsStatistics->d_rewrites));
        }
        rr.registerTheoryRewriter(theory::THEORY_STRINGS,strings.get());
      }
      if (mode == "arrays" || mode == "sets" || mode == "datatypes" || mode == "quantifiers") {
        if (!arrays) arrays.reset(new theory::arrays::TheoryArraysRewriter(&nm,&rr));
        rr.registerTheoryRewriter(theory::THEORY_ARRAYS,arrays.get());
      }
      if (mode == "sets" || mode == "datatypes" || mode == "quantifiers") {
        if (!sets) sets.reset(new theory::sets::TheorySetsRewriter(&nm,false,false));
        rr.registerTheoryRewriter(theory::THEORY_SETS,sets.get());
      }
      if (mode == "datatypes" || mode == "quantifiers") {
        if (!datatypesRewriter) datatypesRewriter.reset(new theory::datatypes::DatatypesRewriter(&nm,&dtEvaluator,dtOptions));
        rr.registerTheoryRewriter(theory::THEORY_DATATYPES,datatypesRewriter.get());
      }
      if (mode == "quantifiers") {
        if (!quantRewriter) quantRewriter.reset(new theory::quantifiers::QuantifiersRewriter(&nm,&rr,quantOptions));
        rr.registerTheoryRewriter(theory::THEORY_QUANTIFIERS,quantRewriter.get());
      }
      std::cout << "-\n";
      continue;
    }
    if (op == "TU")
    {
      using theory::quantifiers::TermUtil;
      std::string action; in >> action;
      auto tf=[](bool b) {return b ? "t" : "f";};
      if (action == "kind") {std::string k; in >> k; Kind c=kindOf(k); std::cout << "tu= assoc:" << tf(TermUtil::isAssoc(c)) << tf(TermUtil::isAssoc(c,true)) << " comm:" << tf(TermUtil::isComm(c)) << tf(TermUtil::isComm(c,true)) << " additive:" << tf(TermUtil::isNonAdditive(c)) << " negate:" << tf(TermUtil::isNegate(c)) << " bool:" << tf(TermUtil::isBoolConnective(c)) << "\n"; continue;}
      if (action == "info") {size_t i; in >> i; const Node& t=live[i]; std::cout << "tu= bool:" << tf(TermUtil::isBoolConnectiveTerm(t)) << " depth:" << TermUtil::getTermDepth(t) << " uconst:" << tf(TermUtil::containsUninterpretedConstant(t)) << " inst:" << tf(TermUtil::hasInstConstAttr(t)) << "\n"; continue;}
      if (action == "theory") {size_t i; in >> i; auto tb=options::TheoryOfMode::THEORY_OF_TERM_BASED; std::cout << "tu= type:" << theory::Theory::theoryOf(live[i]) << " term:" << theory::Theory::theoryOf(live[i],tb) << " owner:" << theory::Theory::theoryOf(live[i],tb,theory::THEORY_ARRAYS) << " leaf:" << tf(theory::Theory::isLeafOf(live[i],theory::THEORY_UF)) << tf(theory::Theory::isLeafOf(live[i],theory::THEORY_ARITH,tb)) << "\n"; continue;}
      if (action == "contains") {size_t q,i; in >> q >> i; std::vector<Node> vars; TermUtil::computeInstConstContainsForQuant(live[q],live[i],vars); std::sort(vars.begin(),vars.end()); std::cout << "tu= count:" << vars.size(); for (const Node& v:vars) std::cout << " " << v.getId(); std::cout << "\n"; continue;}
      if (action == "variable") {size_t q,i; in >> q >> i; std::cout << "tu= number:" << TermUtil::getVariableNum(live[q],live[i]) << "\n"; continue;}
      Node n;
      if (action == "value" || action == "max" || action == "const") {
        std::string t; int v=0; in >> t >> v; TypeNode tn=sortOf(nm,t);
        n=action == "value" ? TermUtil::mkTypeValue(tn,v) : action == "max" ? TermUtil::mkTypeMaxValue(tn) : TermUtil::mkTypeConst(tn,v != 0);
      }
      else if (action == "instconst") {size_t q; std::string t; in >> q >> t; n=NodeManager::mkInstConstant(sortOf(nm,t)); n.setAttribute(theory::InstConstantAttribute(),live[q]);}
      else {
        size_t i; std::string k; in >> i;
        if (action == "simple") n=TermUtil::simpleNegate(live[i]);
        else if (action == "negate") {in >> k; n=TermUtil::mkNegate(kindOf(k),live[i]);}
        else if (action == "ensure") {in >> k; n=TermUtil::ensureType(live[i],sortOf(nm,k));}
        else if (action == "remove") n=TermUtil::getRemoveQuantifiers(live[i]);
        else if (action == "inst") n=TermUtil::getInstConstAttr(live[i]);
        else throw std::runtime_error("unknown term utility");
      }
      if (n.isNull()) std::cout << "cv= null\n"; else std::cout << "cv= " << n.getId() << " p= " << n << "\n";
      live.push_back(n); continue;
    }
    if (op == "RF")
    {
      char mode;
      std::string ctx;
      size_t a, b;
      in >> mode >> ctx >> a >> b;
      auto c = ctx == "PRE_DSL" ? theory::TheoryRewriteCtx::PRE_DSL : ctx == "DSL_SUBCALL" ? theory::TheoryRewriteCtx::DSL_SUBCALL : theory::TheoryRewriteCtx::POST_DSL;
      auto r = mode == 'q' ? quantRewriter->findRule(live[a],live[b],c) : mode == 'd' ? uf->findRule(live[a], live[b], c) : mode == 'b' ? boolean->findRule(live[a], live[b], c) : mode == 'v' ? bv->findRule(live[a], live[b], c) : mode == 'a' ? arith->findRule(live[a],live[b],c) : mode == 'c' ? datatypesRewriter->findRule(live[a],live[b],c) : mode == 't' ? sets->findRule(live[a],live[b],c) : mode == 'x' ? arrays->findRule(live[a],live[b],c) : mode == 's' ? strings->findRule(live[a],live[b],c) : rr.findRule(live[a], live[b], c);
      std::cout << "rule= " << r << "\n";
      continue;
    }
    if (op == "RB" || op == "RU" || op == "RV" || op == "RA" || op == "RS" || op == "RZ" || op == "RT" || op == "RD" || op == "RQ")
    {
      char phase;
      size_t i;
      in >> phase >> i;
      theory::TheoryRewriter* tr = op == "RQ" ? static_cast<theory::TheoryRewriter*>(quantRewriter.get()) : op == "RB" ? static_cast<theory::TheoryRewriter*>(boolean.get()) : op == "RU" ? static_cast<theory::TheoryRewriter*>(uf.get()) : op == "RA" ? static_cast<theory::TheoryRewriter*>(arith.get()) : op == "RD" ? static_cast<theory::TheoryRewriter*>(datatypesRewriter.get()) : op == "RT" ? static_cast<theory::TheoryRewriter*>(sets.get()) : op == "RZ" ? static_cast<theory::TheoryRewriter*>(arrays.get()) : op == "RS" ? static_cast<theory::TheoryRewriter*>(strings.get()) : static_cast<theory::TheoryRewriter*>(bv.get());
      auto r = phase == 'p' ? tr->preRewrite(live[i]) : tr->postRewrite(live[i]);
      std::cout << "rb= " << r.d_node.getId() << " s=" << r.d_status << " p= " << r.d_node << "\n";
      continue;
    }
    if (op == "NT")
    {
      size_t i;
      in >> i;
      NodeConverter c(&nm);
      std::cout << "nt= " << c.convertType(live[i].getType()).getId() << "\n";
      continue;
    }
    if (op == "EV" || op == "EVR" || op == "EVP")
    {
      uint32_t alpha;
      size_t i, count, a, v;
      in >> alpha >> i >> count;
      std::vector<Node> args, vals;
      for (size_t j = 0; j < count; j++)
      {
        in >> a >> v;
        args.push_back(live[a]);
        vals.push_back(live[v]);
      }
      std::unordered_map<Node, Node> visited;
      while (in >> a >> v) { visited[live[a]] = live[v]; }
      if (live[i].isNull()) { std::cout << "ev= null\n"; continue; }
      Node r = op == "EVP" ? theory::EvaluatorPinned(nullptr, alpha).eval(live[i], args, vals, visited)
                           : theory::Evaluator(op == "EVR" ? &rr : nullptr, alpha).eval(live[i], args, vals, visited);
      if (r.isNull()) { std::cout << "ev= null\n"; }
      else { std::cout << "ev= " << r.getId() << " p= " << r << "\n"; }
      continue;
    }
    if (op == "GI")
    {
      std::string k;
      size_t i;
      in >> k >> i;
      std::vector<Node> indices = GenericOp::getIndicesForOperator(kindOf(k), live[i]);
      std::cout << "gi= n=" << indices.size();
      for (const Node& index : indices) { std::cout << " " << index.getId(); }
      std::cout << "\n";
      continue;
    }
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
    if (op == "R")
    {
      size_t i;
      in >> i;
      std::stringstream ss;
      applySettings(in, ss);
      ss << live[i] << " :: " << live[i].getType();
      std::cout << "p= " << escaped(ss.str()) << "\n";
      continue;
    }
    if (op == "GR")
    {
      size_t nv, nn, ns;
      bool rec;
      in >> nv;
      std::vector<Node> vars, nts;
      for (size_t k = 0; k < nv; k++)
      {
        size_t i;
        in >> i;
        vars.push_back(live[i]);
      }
      in >> nn;
      for (size_t k = 0; k < nn; k++)
      {
        size_t i;
        in >> i;
        nts.push_back(live[i]);
      }
      in >> rec >> ns;
      SygusGrammar g(vars, nts);
      for (size_t k = 0; k < ns; k++)
      {
        size_t nt;
        std::string t;
        in >> nt >> t;
        if (t == "r")
        {
          size_t i;
          in >> i;
          g.addRule(nts[nt], live[i]);
        }
        else if (t == "c")
        {
          g.addAnyConstant(nts[nt], nts[nt].getType());
        }
        else
        {
          g.addAnyVariable(nts[nt]);
        }
      }
      std::string text = g.toString();
      TypeNode tn = g.resolve();
      std::vector<TypeNode> order{tn};
      for (size_t k = 0; k < order.size(); k++)
      {
        const DType& dt = order[k].getDType();
        for (size_t c = 0; c < dt.getNumConstructors(); c++)
        {
          for (size_t a = 0; a < dt[c].getNumArgs(); a++)
          {
            TypeNode at = dt[c].getArgType(a);
            if (at.isSygusDatatype()
                && std::find(order.begin(), order.end(), at) == order.end())
            {
              order.push_back(at);
            }
          }
        }
      }
      for (const TypeNode& t : order)
      {
        std::cout << t.getId() << " ";
        datatypes.push_back(t);
      }
      std::string recText = "-";
      if (rec)
      {
        recText = SygusGrammar(vars, tn).toString();
      }
      std::cout << "g= " << text << " | " << recText << "\n";
      continue;
    }
    if (op == "SZ")
    {
      size_t i;
      in >> i;
      std::cout << "sz="
                << theory::datatypes::utils::getSygusTermSize(live[i]) << "\n";
      continue;
    }
    if (op == "RM")
    {
      std::stringstream ss;
      applySettings(in, ss);
      std::string u;
      size_t ns, nt;
      in >> u >> ns;
      options::ioutils::applyModelUninterpPrint(
          ss,
          u == "decl-sort-and-fun"
              ? options::ModelUninterpPrintMode::DeclSortAndFun
          : u == "decl-fun" ? options::ModelUninterpPrintMode::DeclFun
          : u == "dt"       ? options::ModelUninterpPrintMode::Datatype
                            : options::ModelUninterpPrintMode::None);
      smt::Model m(true, "");
      for (size_t k = 0; k < ns; k++)
      {
        std::string sort;
        size_t ne;
        in >> sort >> ne;
        std::vector<Node> elements;
        for (size_t e = 0; e < ne; e++)
        {
          size_t i;
          in >> i;
          elements.push_back(live[i]);
        }
        m.addDeclarationSort(sortOf(nm, sort), elements);
      }
      in >> nt;
      for (size_t k = 0; k < nt; k++)
      {
        size_t i, j;
        in >> i >> j;
        m.addDeclarationTerm(live[i], live[j]);
      }
      ss << m;
      std::cout << "m= " << escaped(ss.str()) << "\n";
      continue;
    }
    if (op == "RC")
    {
      std::stringstream ss;
      applySettings(in, ss);
      std::string t;
      size_t k;
      in >> t >> k;
      if (t == "n")
      {
        std::vector<Node> core;
        for (size_t e = 0; e < k; e++)
        {
          size_t i;
          in >> i;
          core.push_back(live[i]);
        }
        ss << UnsatCore(core);
      }
      else
      {
        std::vector<std::string> names;
        for (size_t e = 0; e < k; e++)
        {
          std::string name;
          in >> name;
          names.push_back(name == "\"\"" ? "" : name);
        }
        ss << UnsatCore(names);
      }
      std::cout << "u= " << escaped(ss.str()) << "\n";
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
    else if (op == "BN")
    {
      size_t i;
      in >> i;
      n = theory::booleans::TheoryBoolRewriter::computeNnfNorm(&nm, live[i]);
    }
    else if (op == "BE")
    {
      char mode; size_t i; in >> mode >> i;
      n = mode == 'e' ? bv->expandDefinition(live[i]) : theory::bv::TheoryBVRewriter::eliminateOverflows(live[i]);
    }
    else if (op == "UR")
    {
      char mode;
      std::string rule;
      size_t i;
      in >> mode >> rule >> i;
      auto id = rewriteRuleOf(rule);
      // The correction to "The overlap rules take any term for a concatenation"
      // (docs/cvc5-changes.md). Mode 'p' runs the rule as it is at the pin.
      bool skip = mode == 's' && rule.rfind("STR_OVERLAP_", 0) == 0
                  && !overlapsConcatenations(id, live[i]);
      if (skip) n = Node::null();
      else n = mode == 'q' ? quantRewriter->rewriteViaRule(id,live[i]) : mode == 'd' ? uf->rewriteViaRule(id, live[i]) : mode == 'b' ? boolean->rewriteViaRule(id, live[i]) : mode == 'v' ? bv->rewriteViaRule(id, live[i]) : mode == 'a' ? arith->rewriteViaRule(id, live[i]) : mode == 'c' ? datatypesRewriter->rewriteViaRule(id,live[i]) : mode == 't' ? sets->rewriteViaRule(id,live[i]) : mode == 'x' ? arrays->rewriteViaRule(id, live[i]) : mode == 's' || mode == 'p' ? strings->rewriteViaRule(id, live[i]) : rr.rewriteViaRule(id, live[i]);
    }
    else if (op == "RX")
    {
      char mode; size_t i; in >> mode >> i;
      n = rr.extendedRewrite(live[i], mode == 'a');
    }
    else if (op == "RXP")
    {
      char mode; size_t i; in >> mode >> i;
      n = theory::quantifiers::ExtendedRewriterPinned(&nm, rr, mode == 'a').extendedRewrite(live[i]);
    }
    else if (op == "RW" || op == "CS" || op == "SH" || op == "NC")
    {
      size_t i;
      in >> i;
      if (op == "RW") n = rr.rewrite(live[i]);
      else if (op == "CS") { SubtypeElimNodeConverter c(&nm); n = c.convert(live[i]); }
      else if (op == "SH") n = ElimShadowNodeConverter::eliminateShadow(live[i]);
      else { NodeConverter c(&nm); n = c.convert(live[i]); }
    }
    else if (op == "GP")
    {
      std::string k;
      in >> k;
      n = nm.mkConst(GenericOp(kindOf(k)));
    }
    else if (op == "GO")
    {
      std::string k;
      size_t i;
      in >> k;
      std::vector<Node> indices;
      while (in >> i) { indices.push_back(live[i]); }
      n = GenericOp::getOperatorForIndices(&nm, kindOf(k), indices);
    }
    else if (op == "GC")
    {
      size_t i;
      in >> i;
      n = GenericOp::getConcreteApp(live[i]);
    }
    else if (op == "SB")
    {
      size_t i;
      int e;
      in >> i >> e;
      n = theory::datatypes::utils::sygusToBuiltin(live[i], e != 0);
    }
    else if (op == "UV")
    {
      std::string sort;
      size_t k;
      in >> sort >> k;
      n = nm.mkConst(UninterpretedSortValue(sortOf(nm, sort), Integer(k)));
    }
    else if (op == "S" || op == "B")
    {
      std::string name, sort;
      in >> name >> sort;
      n = op == "S" ? sm->mkDummySkolem(name, sortOf(nm, sort))
                    : NodeManager::mkBoundVar(name, sortOf(nm, sort));
    }
    else if (op == "AW")
    {
      std::string sort; size_t i; in >> sort >> i;
      n = nm.mkConst(ArrayStoreAll(sortOf(nm,sort),live[i]));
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
      else if (t == "I") { n = c.getInstantiatedConstructor(sortOf(nm,sort)); }
      else if (t == "U") { in >> j; n = c[j].getUpdater(); }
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
    else if (op == "A")
    {
      std::string codes;
      in >> codes;
      std::vector<unsigned> cs;
      if (codes != "-")
      {
        std::istringstream cin(codes);
        std::string c;
        while (std::getline(cin, c, ','))
        {
          cs.push_back(std::stoul(c));
        }
      }
      n = nm.mkConst(String(cs));
    }
    else if (op == "U")
    {
      std::string k;
      uint32_t a = 0;
      uint64_t b = 0;
      in >> k >> a;
      std::string value;
      if (k == "CONST_BITVECTOR") in >> value;
      else in >> b;
      if (k == "CONST_BITVECTOR") n = nm.mkConst(BitVector(a, Integer(value)));
      else if (k == "REGEXP_REPEAT") n = nm.mkConst(RegExpRepeat(a));
      else if (k == "REGEXP_LOOP") n = nm.mkConst(RegExpLoop(a, b));
      else if (k == "BITVECTOR_EXTRACT") n = nm.mkConst(BitVectorExtract(a, b));
      else if (k == "BITVECTOR_BIT") n = nm.mkConst(BitVectorBit(a));
      else if (k == "BITVECTOR_ZERO_EXTEND") n = nm.mkConst(BitVectorZeroExtend(a));
      else if (k == "BITVECTOR_SIGN_EXTEND") n = nm.mkConst(BitVectorSignExtend(a));
      else if (k == "BITVECTOR_REPEAT") n = nm.mkConst(BitVectorRepeat(a));
      else if (k == "BITVECTOR_ROTATE_LEFT") n = nm.mkConst(BitVectorRotateLeft(a));
      else if (k == "BITVECTOR_ROTATE_RIGHT") n = nm.mkConst(BitVectorRotateRight(a));
      else if (k == "INT_TO_BITVECTOR") n = nm.mkConst(IntToBitVector(a));
      else n = nm.mkConst(BitVector(a, b));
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
    if (op == "RW" || op == "RX" || op == "RXP" || op == "CS" || op == "SH" || op == "NC" || op == "UR" || op == "BN" || op == "BE")
    {
      if (n.isNull()) std::cout << "cv= null\n";
      else std::cout << "cv= " << n.getId() << " p= " << n << "\n";
      live.push_back(n);
      continue;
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
  destroyAll(cs);
  datatypes.clear();
  usorts.clear();
  return 0;
}
