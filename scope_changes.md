# Project Scope Changes

This document records the evolution of the project scope from the original proposal
through the final submission, as required by the course submission instructions.

## Original Proposal (Week 5)

**Documentation:** Essay explaining the mathematical correctness proof for BFS,
following CLRS Chapter 22.

**Code:** Formalize BFS correctness in Lean 4 to prove that `BFS_ConnectedCompAux`
computes distances agreeing with `SimpleGraph.dist`. DFS bug fix and correctness
proof as a secondary goal.

## Week 7 Scope Adjustment

After successfully setting up the environment (`lake exe cache get` resolved a
`proofwidgets` build failure), I read the full repository structure and discovered
that DGAlgorithms is primarily a formalization of the PN and LOCAL models of
distributed computing, not a graph traversal library. The BFS/DFS code in
`Fingraph.lean` is a separate, earlier file not connected to the main formalization.

**Adjustment:** Redirected primary goal to `PNNetwork.cycle_cover` (completing
a covering map construction with three `sorry`s) and `LocallyCovering.trans`
(transitivity of local indistinguishability) as a secondary goal.

## Week 8 Scope Adjustment

After further reading, the `PNNetwork.cycle_cover` construction requires substantial
`Fin` arithmetic that proved difficult to complete at my Lean 4 experience level
within the available time.

**Adjustment:** Returned to `Fingraph.lean` with a more focused goal that is proving
a single foundational correctness property for BFS rather than the full correctness
theorem. The chosen lemma is `BFS_visited_grows`: the visited set is monotonically
non-decreasing during BFS execution.

## Final Submission

**Documentation:** Essay overviewing the DGAlgorithms project and situating
`BFS_visited_grows` within it (option: overview of existing formalization project).

**Code:** `BFS_visited_grows` proved by strong induction on the complement
cardinality, verified clean with `#print axioms` (no `sorry`, no custom axioms).
Additionally, `GraphTheoryBasics.lean` contains the Chapter 2 complement duality
theorems from `Basics.lean` with added documentation comments.

## Justification

The final scope is appropriate because:
1. `BFS_visited_grows` is  my contribution. 
2. The proof is non-trivial: simple list induction fails because BFS modifies
   the queue; strong induction on the complement cardinality (mirroring the
   termination argument) is required.
3. The result is mathematically meaningful. It is the necessary first lemma
   for any further BFS correctness proof in this codebase.
