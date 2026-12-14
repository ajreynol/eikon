//! Port of src/proof/resolution_proofs_util.{h,cpp}.
//!
//! Utilities for resolution proofs. Tracing is omitted. eikon corrects one
//! defect of cvc5's, at its place (docs/cvc5-changes.md, "Eliminating
//! crowding literals resolves a single premise"). cvc5 sorts the
//! crowding literals by their last inclusion with `std::sort`, which leaves
//! the order of ties to the library; eikon's sort is stable
//! (docs/porting.md, "Sorting leaves ties in their order").

use std::collections::{BTreeMap, HashSet};
use std::fmt;

use crate::expr::node::Node;
use crate::proof::proof::CDProof;
use crate::proof::proof_generator::CDPOverwrite;
use crate::proof::proof_node_manager::ProofNodeManager;
use crate::{AlwaysAssert, Assert, Kind, NodeManager, ProofRule, TNode};

/// The information relevant for converting CHAIN_M_RESOLUTION steps into
/// CHAIN_RESOLUTION+FACTORING steps when "crowding literals" are present. See
/// `ProofPostprocessCallback::eliminateCrowdingLits` for more information.
#[derive(Clone, Copy)]
struct CrowdingLitInfo {
    /// Index of last (left-to-right) premise to introduce this crowding literal
    d_lastInclusion: usize,
    /// Index of last premise to eliminate this crowding literal
    d_eliminator: usize,
    /// Whether there are only crowding/conclusion literals in the eliminator.
    d_onlyCrowdAndConcLitsInElim: bool,
    /// Maximum position to which the eliminator premise can be moved without
    /// changing the behavior of the resolution chain. Note this only applies when
    /// d_onlyCrowdAndConcLitsInElim is true.
    d_maxSafeMovePosition: usize,
}

impl Default for CrowdingLitInfo {
    fn default() -> Self {
        Self {
            d_lastInclusion: usize::MAX,
            d_eliminator: usize::MAX,
            d_onlyCrowdAndConcLitsInElim: false,
            d_maxSafeMovePosition: usize::MAX,
        }
    }
}

impl fmt::Display for CrowdingLitInfo {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{{{}, {}, ", self.d_lastInclusion, self.d_eliminator)?;
        if self.d_onlyCrowdAndConcLitsInElim {
            write!(out, "true, {}", self.d_maxSafeMovePosition)?;
        } else {
            write!(out, "false")?;
        }
        write!(out, "}}")
    }
}

/// When given children and args lead to different sets of literals in a
/// conclusion depending on whether macro resolution or chain resolution is
/// applied, the literals that appear in the chain resolution result, but not
/// in the macro resolution result, from now on "crowding literals", are
/// literals removed implicitly by macro resolution. For example
///
/// ```text
///      l0 v l0 v l0 v l1 v l2    ~l0 v l1   ~l1
/// (1)  ----------------------------------------- CHAIN_M_RES
///                 l2
/// ```
///
/// but
///
/// ```text
///      l0 v l0 v l0 v l1 v l2    ~l0 v l1   ~l1
/// (2)  ---------------------------------------- CHAIN_RES
///                l0 v l0 v l1 v l2
/// ```
///
/// where l0 and l1 are crowding literals in the second proof.
///
/// There are two views for how CHAIN_M_RES implicitly removes the crowding
/// literal, i.e., how CHAIN_M_RES can be expanded into CHAIN_RES so that
/// crowding literals are removed. The first is that (1) becomes
///
/// ```text
///  l0 v l0 v l0 v l1 v l2  ~l0 v l1  ~l0 v l1  ~l0 v l1  ~l1  ~l1  ~l1  ~l1
///  ---------------------------------------------------------------- CHAIN_RES
///                                 l2
/// ```
///
/// via the repetition of the premise responsible for removing more than one
/// occurrence of the crowding literal. The issue however is that this
/// expansion is exponential. Note that (2) has two occurrences of l0 and one
/// of l1 as crowding literals. However, by repeating ~l0 v l1 two times to
/// remove l0, the clause ~l1, which would originally need to be repeated only
/// one time, now has to be repeated two extra times on top of that one. With
/// multiple crowding literals and their elimination depending on premises that
/// themselves add crowding literals one can easily end up with resolution
/// chains going from dozens to thousands of premises. Such examples do occur
/// in practice, even in our regressions.
///
/// The second way of expanding CHAIN_M_RES, which avoids this exponential
/// behavior, is so that (1) becomes
///
/// ```text
///      l0 v l0 v l0 v l1 v l2
/// (4)  ---------------------- FACTORING
///      l0 v l1 v l2                       ~l0 v l1
///      ------------------------------------------- CHAIN_RES
///                   l1 v l1 v l2
///                  ------------- FACTORING
///                     l1 v l2                   ~l1
///                    ------------------------------ CHAIN_RES
///                                 l2
/// ```
///
/// This method first determines what are the crowding literals by checking
/// what literals occur in clauseLits that do not occur in targetClauseLits
/// (the latter contains the literals from the original CHAIN_M_RES conclusion
/// while the former the literals from a direct application of CHAIN_RES). Then
/// it builds a proof such as (4) and adds the steps to cdp. The final
/// conclusion is returned.
///
/// Note that in the example the CHAIN_RES steps introduced had only two
/// premises, and could thus be replaced by a RESOLUTION step, but since we
/// general there can be more than two premises we always use CHAIN_RES.
///
/// Note that when reorderPremises is true we will (potentially)
/// reorder the premises so that the clauses eliminating crowding literals are
/// moved further down the chain (when it is safe to do so), so that the number
/// of breaks introduced to the chain, as illustrated above, is minimized.
///
/// @param reorderPremises Whether to optimize elemination by reordering premises
/// @param clauseLits literals in the conclusion of a CHAIN_RESOLUTION step
/// with children and args[1:]
/// @param clauseLits literals in the conclusion of a CHAIN_M_RESOLUTION step
/// with children and args
/// @param children a list of clauses
/// @param args a list of arguments to a CHAIN_M_RESOLUTION step
/// @param cdp a CDProof
/// @return The resulting node of transforming CHAIN_M_RESOLUTION into
/// CHAIN_RESOLUTION according to the above idea.
#[allow(clippy::too_many_arguments)]
pub fn eliminateCrowdingLits(
    nm: &NodeManager,
    reorderPremises: bool,
    clauseLits: &[Node],
    targetClauseLits: &[Node],
    children: &[Node],
    args: &[Node],
    cdp: &CDProof,
    pnm: &ProofNodeManager,
) -> Node {
    let mut newChildren: Vec<Node> = children.to_vec();
    let mut newArgs: Vec<Node> = args.to_vec();
    let trueNode = nm.mkConst(&true);
    // get crowding lits and the position of the last clause that includes
    // them. The factoring step must be added after the last inclusion and before
    // its elimination.
    let mut crowding: HashSet<Node> = HashSet::default();
    let childrenSize = children.len();
    let mut lastInclusion: Vec<(Node, usize)> = Vec::new();
    // for each crowding lit, the information that is used to eliminate it
    let mut crowdLitsInfo: BTreeMap<Node, CrowdingLitInfo> = BTreeMap::new();
    // positions of eliminators of crowding literals, which are the positions of
    // the clauses that eliminate crowding literals *after* their last inclusion
    let mut eliminators: Vec<usize> = Vec::new();
    for clauseLit in clauseLits {
        // repeated crowding literal or conclusion literal
        if crowding.contains(clauseLit) || targetClauseLits.contains(clauseLit) {
            continue;
        }
        let crowdLit = clauseLit.clone();
        crowding.insert(crowdLit.clone());
        // found crowding lit, now get its last inclusion position, which is the
        // position of the last resolution link that introduces the crowding
        // literal. Note that this position has to be *before* the last link, as a
        // link *after* the last inclusion must eliminate the crowding literal.
        let mut j = childrenSize - 1;
        while j > 0 {
            // notice that only non-singleton clauses may be introducing the
            // crowding literal, so we only care about non-singleton OR nodes. We
            // check then against the kind and whether the whole OR node occurs as a
            // pivot of the respective resolution
            if newChildren[j - 1].getKind() != Kind::OR {
                j -= 1;
                continue;
            }
            let pivotIndex = 2 * (j - 1);
            if newArgs[pivotIndex] == newChildren[j - 1]
                || newArgs[pivotIndex].notNode() == newChildren[j - 1]
            {
                j -= 1;
                continue;
            }
            if (&newChildren[j - 1]).into_iter().any(|c| *c == crowdLit) {
                break;
            }
            j -= 1;
        }
        Assert!(j > 0);
        lastInclusion.push((crowdLit.clone(), j - 1));
        let mut info = CrowdingLitInfo {
            d_lastInclusion: j - 1,
            ..Default::default()
        };

        // get elimination position, starting from the following link as the last
        // inclusion one. The result is the last (in the chain, but first from
        // this point on) resolution link that eliminates the crowding literal. A
        // literal l is eliminated by a link if it contains a literal l' with
        // opposite polarity to l.
        while j < childrenSize {
            let posFirst = newArgs[(2 * j) - 1] == trueNode;
            let pivot = newArgs[2 * j].clone();
            // To eliminate the crowding literal (crowdLit), the clause must contain
            // it with opposite polarity. There are three successful cases,
            // according to the pivot and its sign
            //
            // - crowdLit is the same as the pivot and posFirst is true, which means
            //   that the clause contains its negation and eliminates it
            //
            // - crowdLit is the negation of the pivot and posFirst is false, so the
            //   clause contains the node whose negation is crowdLit. Note that this
            //   case may either be crowdLit.notNode() == pivot or crowdLit ==
            //   pivot.notNode().
            if (crowdLit == pivot && posFirst)
                || (crowdLit.notNode() == pivot && !posFirst)
                || (pivot.notNode() == crowdLit && !posFirst)
            {
                eliminators.push(j);
                break;
            }
            j += 1;
        }
        // eikon: where cvc5 reads the back of an empty vector, this panics.
        info.d_eliminator = *eliminators
            .last()
            .expect("an eliminator of a crowding literal");
        crowdLitsInfo.insert(crowdLit, info);
        AlwaysAssert!(j < childrenSize);
    }
    Assert!(!lastInclusion.is_empty());
    let numCrowding = lastInclusion.len();
    // order map so that we process crowding literals in the order of the clauses
    // that last introduce them
    lastInclusion.sort_by_key(|a| a.1);
    // order eliminators
    eliminators.sort();
    if reorderPremises {
        // compute extra information. We are trying to determine if we can move
        // crowding literal eliminators further to the right in the resolution
        // chain. This will reduce the number of divisions to the chain to be made
        // in the expansion below. Currently we determine this moving worthwhile
        // when the eliminator has no non-crowding, non-conclusion, non-pivot
        // literals, since they would necessarily be eliminated somewhere down the
        // road, and moving the premise beyond that point would break the resolution
        // chain. While this may also happen for conclusion and other crowding
        // literals, we can compute the safe point to move relatively cheaply.
        for inclusion in &lastInclusion {
            let crowdingLit = inclusion.0.clone();
            let elim = crowdLitsInfo
                .entry(crowdingLit.clone())
                .or_default()
                .d_eliminator;
            // Since this primise is an eliminator, if it's an OR it can only be a
            // singleton if the crowding literal is its negation.
            let mut maxSafeMove = childrenSize;
            let numLits = if newChildren[elim].getKind() != Kind::OR
                || (crowdingLit.getKind() == Kind::NOT && crowdingLit[0] == newChildren[elim])
            {
                1
            } else {
                newChildren[elim].getNumChildren()
            };
            // unit eliminators can be moved to the end
            if numLits == 1 {
                let info = crowdLitsInfo.entry(crowdingLit.clone()).or_default();
                info.d_onlyCrowdAndConcLitsInElim = true;
                info.d_maxSafeMovePosition = maxSafeMove;
                continue;
            }
            // how many non-crowding non-conclusion lits
            let mut regularLits: u32 = 0;
            // only search while it's possible (no non-crowding, non-conclusion,
            // non-pivot literals) or worthwhile (would move at least one
            // position). Note that there will always be at least one "regular"
            // literal, i.e., the pivot that eliminates the crowding literal.
            //
            // eikon: as in cvc5, maxSafeMove - elim wraps around when maxSafeMove
            // has dropped below elim, as do the bounds computed from it below.
            let mut j = 0;
            while j < numLits && regularLits <= 1 && maxSafeMove.wrapping_sub(elim) > 1 {
                let lit = Node::from(&newChildren[elim][j]);
                let isCrowdingLit = crowding.contains(&lit);
                // if not crowding and not in conclusion it's a regular literal
                if !isCrowdingLit && !targetClauseLits.contains(&lit) {
                    regularLits += 1;
                    j += 1;
                    continue;
                }
                // If it's a crowding literal we know it's unsafe to move this premise
                // beyond its last inclusion
                if isCrowdingLit {
                    Assert!(crowdLitsInfo.contains_key(&lit));
                    let lastInc = crowdLitsInfo
                        .entry(lit.clone())
                        .or_default()
                        .d_lastInclusion;
                    maxSafeMove = if lastInc < maxSafeMove {
                        lastInc
                    } else {
                        maxSafeMove
                    };
                }
                // We check the pivots of the steps until the current limit
                // (maxSafeMove). If this literal is a pivot in any such step then it is
                // unsafe to move the eliminator beyond it. That then becomes the new
                // limit. The literal is such a pivot if it matches a lhs pivot, i.e.,
                // the same as a (pivot, +pol) or the negation of a (pivot, -pol).
                let mut k = 2 * (elim + 1) - 1;
                let checkLim = (2 * maxSafeMove).wrapping_sub(1);
                while k < checkLim {
                    let posPivot = newArgs[k] == trueNode;
                    if (lit == newArgs[k + 1] && posPivot)
                        || (lit == newArgs[k + 1].notNode() && !posPivot)
                    {
                        maxSafeMove = k.div_ceil(2);
                        break;
                    }
                    k += 2;
                }
                j += 1;
            }
            // If there is a single regular literal, all other are either crowiding or
            // conclusion literals.
            if regularLits == 1 && maxSafeMove > elim && maxSafeMove - elim > 1 {
                let info = crowdLitsInfo.entry(crowdingLit.clone()).or_default();
                info.d_onlyCrowdAndConcLitsInElim = true;
                info.d_maxSafeMovePosition = maxSafeMove;
            }
        }
        // Every eliminator can be moved, without loss of generality, up to the
        // immediate position before a clause that eliminates one its non-pivot
        // literals. We also add restrict the move to be up to the minimal last
        // inclusion of a crowding literal, as moving beyond that would require
        // recomputing the information of that crowding literal. So for example, an
        // eliminator in position i, which has only crowding/conclusion literals
        // that are not eliminated before a minimun last inclusion position i+1000,
        // can be moved anywhere in the premises between i and i+999. This is the
        // case since all the literals that are introduced by the eliminator are
        // going to be killed (or preserved for conclusion) only starting at i+1000.
        //
        // Given the above we proceed, based on the crowding lits information, to
        // move up to maximum all eliminators.
        //
        // We will use std::rotate to do the moving of the premises, which moves to
        // target position (first argument) an interval [l, u), where l and u are
        // the second and third arguments. For each eliminator in position i that
        // has a minimum crowding last inclusion k bigger than i + 1, we do the
        // moving with arguments (i, i+1, k). As a consequence newChildren[i] will
        // move to position k-1. Since we are moving premises we also need to move
        // arguments. The polarity/pivot of the eliminator in position i are (2*i)
        // -1 and 2*i. So the rotation in the arguments is with (2*i-1, 2*i+1,
        // 2*k-1).
        //
        // This guys will be used to search for the position of the eliminator
        // within newChildren after the moves below. This is necessary because an
        // eliminator originally moved to position k can end up in some position
        // before k if any other eliminator is moved ahead of k
        let mut counterMoved: u32 = 0;
        for (i, inclusion) in lastInclusion.iter().enumerate() {
            let crowdingLit = inclusion.0.clone();
            let info = *crowdLitsInfo.entry(crowdingLit.clone()).or_default();
            let elim = info.d_eliminator;
            let maxSafeMove = info.d_maxSafeMovePosition;
            Assert!(
                maxSafeMove >= elim,
                "{i}-th crowding lit {} has info {info}",
                crowdingLit.toString()
            );
            if !info.d_onlyCrowdAndConcLitsInElim || maxSafeMove - elim <= 1 {
                continue;
            }
            counterMoved += 1;
            newChildren[elim..maxSafeMove].rotate_left(1);
            newArgs[(2 * elim) - 1..(2 * maxSafeMove) - 1].rotate_left(2);
            // Being pedantic here we should assert that the rotated
            // newChildren/newArgs still yield the same conclusion with a
            // CHAIN_M_RESOLUTION step. However this can be very expensive to check,
            // so we don't do this. Only if one is debugging this code this test
            // should be added.

            // Now we need to update the indices, since we have changed newChildren.
            // For every crowding literal whose information indices are in the
            // interval [elim+1, maxSafeMove), these indices should be decremented
            // by 1.
            for (first, second) in crowdLitsInfo.iter_mut() {
                // guarantee we update who we just moved...
                if *first == crowdingLit {
                    second.d_eliminator = maxSafeMove - 1;
                    continue;
                }
                // can update lastInclusion, eliminator and maxSafeMovePosition
                if second.d_lastInclusion > elim && second.d_lastInclusion < maxSafeMove {
                    second.d_lastInclusion -= 1;
                }
                if second.d_eliminator > elim && second.d_eliminator < maxSafeMove {
                    second.d_eliminator -= 1;
                }
                if second.d_onlyCrowdAndConcLitsInElim
                    && second.d_maxSafeMovePosition > elim
                    && second.d_maxSafeMovePosition < maxSafeMove
                {
                    second.d_maxSafeMovePosition -= 1;
                }
            }
        }
        if counterMoved != 0 {
            // lastInclusion order will not have changed, so we just traverse in the
            // same way and update
            for p in lastInclusion.iter_mut() {
                p.1 = crowdLitsInfo
                    .entry(p.0.clone())
                    .or_default()
                    .d_lastInclusion;
            }
            // since eliminators may have changed drastically, we fully recompute
            eliminators.clear();
            for second in crowdLitsInfo.values() {
                eliminators.push(second.d_eliminator);
            }
            eliminators.sort();
        }
    }
    // TODO (cvc4-wishues/issues/77): implement also simpler version and compare
    //
    // We now start to break the chain, one step at a time. Naively this breaking
    // down would be one resolution/factoring to each crowding literal, but we can
    // merge some of the cases. We do the following:
    //
    //
    // lastClause   children[start] ... children[end]
    // ---------------------------------------------- CHAIN_RES
    //         C
    //    ----------- FACTORING
    //    lastClause'                children[start'] ... children[end']
    //    -------------------------------------------------------------- CHAIN_RES
    //                                    ...
    //
    // where
    //   lastClause_0 = children[0]
    //   start_0 = 1
    //   end_0 = eliminators[0] - 1
    //   start_i+1 = nextGuardedElimPos - 1
    //
    // The important point is how end_i+1 is computed. It is based on what we call
    // the "nextGuardedElimPos", i.e., the next elimination position that requires
    // removal of duplicates. The intuition is that a factoring step may eliminate
    // the duplicates of crowding literals l1 and l2. If the last inclusion of l2
    // is before the elimination of l1, then we can go ahead and also perform the
    // elimination of l2 without another factoring. However if another literal l3
    // has its last inclusion after the elimination of l2, then the elimination of
    // l3 is the next guarded elimination.
    //
    // To do the above computation then we determine, after a resolution/factoring
    // step, the first crowded literal to have its last inclusion after "end". The
    // first elimination position to be bigger than the position of that crowded
    // literal is the next guarded elimination position.
    let mut lastElim: usize = 0;
    let mut lastClause = newChildren[0].clone();
    let mut childrenRes: Vec<Node> = Vec::new();
    let mut childrenResArgs: Vec<Node> = Vec::new();
    let mut resPlaceHolder;
    let mut nextGuardedElimPos = eliminators[0];
    loop {
        let start = lastElim + 1;
        let end = nextGuardedElimPos - 1;
        childrenRes.push(lastClause.clone());
        // note that the interval of insert is exclusive in the end, so we add 1
        childrenRes.extend_from_slice(&newChildren[start..end + 1]);
        childrenResArgs.extend_from_slice(&newArgs[(2 * start) - 1..(2 * end) + 1]);
        let mut cpols: Vec<Node> = Vec::new();
        let mut clits: Vec<Node> = Vec::new();
        for pair in childrenResArgs.chunks(2) {
            cpols.push(pair[0].clone());
            clits.push(pair[1].clone());
        }
        let cargs = vec![
            nm.mkNode(Kind::SEXPR, &cpols),
            nm.mkNode(Kind::SEXPR, &clits),
        ];
        // eikon: when the first eliminator is the second premise, cvc5 checks
        // a resolution of the first premise alone, which reads past the end
        // of the empty arguments (docs/cvc5-changes.md, "Eliminating
        // crowding literals resolves a single premise"). eikon factors the
        // first premise directly, as the figure above does.
        if childrenRes.len() == 1 {
            resPlaceHolder = lastClause.clone();
        } else {
            resPlaceHolder = pnm.getChecker().checkDebug(
                ProofRule::CHAIN_RESOLUTION,
                &childrenRes,
                &cargs,
                &Node::null(),
            );
            cdp.addStep(
                &resPlaceHolder,
                ProofRule::CHAIN_RESOLUTION,
                &childrenRes,
                &cargs,
                false,
                CDPOverwrite::ASSUME_ONLY,
            );
        }
        // I need to add factoring if end < children.size(). Otherwise, this is
        // to be handled by the caller
        if end < childrenSize - 1 {
            lastClause = pnm.getChecker().checkDebug(
                ProofRule::FACTORING,
                std::slice::from_ref(&resPlaceHolder),
                &[],
                &Node::null(),
            );
            if !lastClause.isNull() {
                cdp.addStep(
                    &lastClause,
                    ProofRule::FACTORING,
                    std::slice::from_ref(&resPlaceHolder),
                    &[],
                    false,
                    CDPOverwrite::ASSUME_ONLY,
                );
            } else {
                lastClause = resPlaceHolder.clone();
            }
        } else {
            lastClause = resPlaceHolder.clone();
            break;
        }
        // update for next round
        childrenRes.clear();
        childrenResArgs.clear();
        lastElim = end;

        // find the position of the last inclusion of the next crowded literal
        let mut nextCrowdedInclusionPos = numCrowding;
        for (i, inclusion) in lastInclusion.iter().enumerate() {
            if inclusion.1 > lastElim {
                nextCrowdedInclusionPos = i;
                break;
            }
        }
        // if there is none, then the remaining literals will be used in the next
        // round
        nextGuardedElimPos = childrenSize;
        if nextCrowdedInclusionPos != numCrowding {
            nextGuardedElimPos = newChildren.len();
            for &eliminator in eliminators.iter().take(numCrowding) {
                //  nextGuardedElimPos is the largest element of
                // eliminators bigger the next crowded literal's last inclusion
                if eliminator > lastInclusion[nextCrowdedInclusionPos].1 {
                    nextGuardedElimPos = eliminator;
                    break;
                }
            }
            Assert!(nextGuardedElimPos < childrenSize);
        }
    }
    lastClause
}

/// Whether the result of a resolution corresponds to a singleton clause
///
/// Viewing a node as a clause (i.e., as a list of literals), whether a node of
/// the form (or t1 ... tn) corresponds to the clause [t1, ..., tn]) or to the
/// clause [(or t1 ... tn)] can be ambiguous in different settings.
///
/// This method determines whether a node `res`, corresponding to the result of
/// a resolution inference with premises `children` and arguments `args` (see
/// proof_rule.h for more details on the inference), is a singleton clause
/// (i.e., a clause with a single literal).
///
/// It does so relying on the fact that `res` is only a singleton if it occurs
/// as a child in one of the premises and is not eliminated afterwards. So we
/// search for `res` as a subterm of some child, which would mark its last
/// insertion into the resolution result. If `res` does not occur as the pivot
/// to be eliminated in a subsequent premise, then, and only then, it is a
/// singleton clause.
///
/// @param res the result of a resolution inference
/// @param children the premises for the resolution inference
/// @param args the arguments, i.e., the pivots and their polarities, for the
/// resolution inference
/// @return whether `res` is a singleton clause
pub fn isSingletonClause(res: &TNode, children: &[Node], args: &[Node]) -> bool {
    if res.getKind() != Kind::OR {
        return true;
    }
    let res = Node::from(res);
    let trueNode = res.getNodeManager().mkConst(&true);
    // Find out the last child to introduced res, if any. We only need to
    // look at the last one because any previous introduction would have
    // been eliminated.
    //
    // After the loop finishes i is the index of the child C_i that
    // introduced res. If i=0 none of the children introduced res as a
    // subterm and therefore it cannot be a singleton clause.
    let mut i = children.len();
    while i > 0 {
        // only non-singleton clauses may be introducing
        // res, so we only care about non-singleton or nodes. We check then
        // against the kind and whether the whole or node occurs as a pivot of
        // the respective resolution
        if children[i - 1].getKind() != Kind::OR {
            i -= 1;
            continue;
        }
        let pivotIndex = if i != 1 { 2 * (i - 1) - 1 } else { 1 };
        if args[pivotIndex] == children[i - 1] || args[pivotIndex].notNode() == children[i - 1] {
            i -= 1;
            continue;
        }
        // if res occurs as a subterm of a non-singleton premise
        if (&children[i - 1]).into_iter().any(|c| *c == res) {
            break;
        }
        i -= 1;
    }

    // If res is a subterm of one of the children we still need to check if
    // that subterm is eliminated
    if i > 0 {
        let mut posFirst = if i == 1 {
            args[0] == trueNode
        } else {
            args[(2 * (i - 1)) - 2] == trueNode
        };
        let mut pivot = if i == 1 {
            args[1].clone()
        } else {
            args[(2 * (i - 1)) - 1].clone()
        };

        // Check if it is eliminated by the previous resolution step
        if (res == pivot && !posFirst)
            || (res.notNode() == pivot && posFirst)
            || (pivot.notNode() == res && posFirst)
        {
            // We decrease i by one, since it could have been the case that i
            // was equal to children.size(), so that we return false in the end
            i -= 1;
        } else {
            // Otherwise check if any subsequent premise eliminates it
            while i < children.len() {
                posFirst = args[(2 * i) - 2] == trueNode;
                pivot = args[(2 * i) - 1].clone();
                // To eliminate res, the clause must contain it with opposite
                // polarity. There are three successful cases, according to the
                // pivot and its sign
                //
                // - res is the same as the pivot and posFirst is true, which
                // means that the clause contains its negation and eliminates it
                //
                // - res is the negation of the pivot and posFirst is false, so
                // the clause contains the node whose negation is res. Note that
                // this case may either be res.notNode() == pivot or res ==
                // pivot.notNode().
                if (res == pivot && posFirst)
                    || (res.notNode() == pivot && !posFirst)
                    || (pivot.notNode() == res && !posFirst)
                {
                    break;
                }
                i += 1;
            }
        }
    }
    // if not eliminated (loop went to the end), then it's a singleton
    // clause
    i == children.len()
}
