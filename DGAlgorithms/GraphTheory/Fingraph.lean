/-
  Math 157A — Final Project Code Component
  Title: BFS Monotonicity for Finite Simple Graphs

  SETUP INSTRUCTIONS:
  This file requires Lean 4 with Mathlib and Batteries. To compile:
    1. Place this file inside the DGAlgorithms repository:
         https://github.com/Shreyas4991/DGAlgorithms
    2. Run `lake exe cache get` followed by `lake build`
    3. Open in VS Code with the Lean 4 extension installed.

  OVERVIEW:
  This file is part of the DGAlgorithms formalization project, which formalizes
  the textbook "Distributed Algorithms 2020" by Juho Hirvonen and Jukka Suomela.
  It defines a finite simple graph structure (SimpleFinGraph), implements BFS and
  DFS traversal algorithms with verified termination, and proves the lemma
  BFS_visited_grows — the first machine-checked correctness property for the BFS
  implementation in this codebase.

  ORIGINAL CONTRIBUTION:
  Everything above the comment "-- Final theorem" is pre-existing work by
  Shreyas Srinivas (github.com/Shreyas4991). The lemma BFS_visited_grows and
  its proof are the original contribution of this project.

  AXIOMS USED:
  #print axioms BFS_visited_grows produces:
    'DG.BFS_visited_grows' depends on axioms:
      [propext, Classical.choice, Quot.sound]
  These are the standard foundational axioms of Lean 4 / Mathlib.
  No sorry placeholders and no custom axioms were used.
-/

import Mathlib
import Batteries

open SimpleGraph
namespace DG

-- This is a multigraph

set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-
  Type variable setup. V is the vertex type, assumed to be:
    - FinEnum: finitely enumerable (gives us FinEnum.toList V for iteration)
    - DecidableEq: equality is decidable (needed for Finset membership checks)
    - Repr: has a string representation (for display purposes)
  G is a SimpleGraph on V with decidable adjacency.
-/

variable (V : Type)
variable [iFin : FinEnum V] [iDec : DecidableEq V] [Repr V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-
  SimpleFinGraph is a finite simple graph representation using adjacency lists.
  Each vertex v maps to a Finset of its neighbors. The structure enforces:
    - symmetry: if w is a neighbor of v, then v is a neighbor of w
    - looplessness: no vertex is its own neighbor
  This is more computational than Mathlib's SimpleGraph, which uses a relation.
-/

structure SimpleFinGraph where
  adj : V → Finset V
  symm : ∀ v w, w ∈ adj v → v ∈ adj w
  loopless : ∀ v, v ∉ adj v

/-
  Convert a Mathlib SimpleGraph to a SimpleFinGraph by converting the
  adjacency relation to a Finset for each vertex using toFinset.
-/

def fromSimpleGraph : SimpleFinGraph V := {
  adj := fun v => {w | G.Adj v w}.toFinset,
  symm := by
    intro v w hvw
    have h' : G.Adj v w := by
      simpa [Set.toFinset_setOf] using hvw
    have h'' : G.Adj w v := G.symm h'
    simpa [Set.toFinset_setOf] using h''
  loopless := by
    intro v hv
    have h' : G.Adj v v := by
      simpa [Set.toFinset_setOf] using hv
    exact (G.loopless : Std.Irrefl G.Adj).1 v h'
}

/-
  Convert a SimpleFinGraph back to a Mathlib SimpleGraph by interpreting
  adjacency as set membership in the neighbor Finset.
-/

def toSimpleGraph (g : SimpleFinGraph V): SimpleGraph V := {
  Adj := fun v w => v ∈ g.adj w,
  symm := by
    intro x y hxy
    exact g.symm y x hxy
  loopless := { irrefl := fun v => g.loopless v }
}

/-- The degree of vertex v: the number of neighbors it has. -/
def deg_v (g : SimpleFinGraph V) (v : V) : ℕ := (g.adj v).card

/-- A vertex is isolated if it has no neighbors. -/
def isIsolated (g : SimpleFinGraph V) (v : V) : Prop :=
  (g.adj v) = ∅



omit iFin iDec [Repr V] in
/-- An isolated vertex v cannot appear in any other vertex's adjacency list.
    Proof: if v ∈ adj w then by symmetry w ∈ adj v, contradicting isolation. -/

lemma isolated_not_sink (g : SimpleFinGraph V) (v : V) (h : isIsolated V g v)
  : ∀ w : V, ¬ v ∈ g.adj w := by
  intro w hcontra
  have h' : g.adj v = ∅ := h
  have : False := by
    have := g.symm w v hcontra
    simpa [h'] using this
  exact this

/-- A clique is a graph where every vertex is adjacent to every other vertex. -/
def isClique (g : SimpleFinGraph V) : Prop :=
  ∀ v w : V, w ∈ g.adj v

/-- An empty graph has no edges at all. -/
def isEmpty (g : SimpleFinGraph V) : Prop :=
  ∀ v w : V, ¬ w ∈ g.adj v

/-
  Walk and path definitions using lists of vertices.
  A walk is a list of vertices where consecutive vertices are adjacent.
  A path is a walk with no repeated vertices, tracked via a visited boolean function.
  A cycle is a path of length ≥ 3 where the last vertex is adjacent to the first.
-/

def isWalkList (g : SimpleFinGraph V) (w : List V) : Prop :=
  match w with
  | [] => True
  | [_] => True
  | x :: y :: xs => y ∈ g.adj  x ∧ isWalkList g (y :: xs)

def isPathListAux (g : SimpleFinGraph V) (w : List V) (visited : V → Bool) :=
  match w with
  | [] => True
  | [_] => True
  | x :: y :: xs =>
      y ∈  g.adj x ∧ visited y = false ∧ isPathListAux g (y :: xs) (fun i => if i == y then true else visited i)

def isPathList (g : SimpleFinGraph V) (w : List V) :=
  isPathListAux V g w (fun _ => false)

def isCycleList (g : SimpleFinGraph V) (w : List V) (h : w.length ≥ 3) :=
  isPathList V g w ∧
    (w.get ⟨0, by
      have h2 : 2 < w.length := Nat.succ_le_iff.mp h
      exact Nat.lt_trans (by decide) h2
    ⟩) ∈ g.adj (w.get ⟨w.length.pred, by
      have h2 : 2 < w.length := Nat.succ_le_iff.mp h
      have h0 : 0 < w.length := Nat.lt_trans (by decide) h2
      exact Nat.pred_lt (ne_of_gt h0)
    ⟩)



/-
  DFS_ConnectedCompAux implements depth-first search using a stack (List V).
  At each step it pops the top of the stack. If already visited, it halts
  (note: this is a known limitation — a correct DFS would pop and continue).
  If not visited, it pushes unvisited neighbors onto the front of the stack
  (LIFO order) and marks the top as visited.

  Termination is proved by showing (visitedᶜ).card strictly decreases:
  each recursive call adds exactly one new vertex to visited, so the
  complement shrinks by at least one element per step.
-/
def DFS_ConnectedCompAux (g : SimpleFinGraph V)
  (stack : List V)
  (visited : Finset V) :=
  match stack with
  | [] => (visited, stack)
  | top :: _ =>
      if h_vis : top ∈ visited then
        (visited, stack)
      else
        let nbrs := List.filter (fun w ↦ w ∈ g.adj top ∧ w ∉ visited) (FinEnum.toList V)
        let newstack := nbrs ++ stack
        let newVis := visited ∪ {top}
        DFS_ConnectedCompAux g newstack newVis
    termination_by (visitedᶜ).card
    decreasing_by
      simp_wf
      have htop : top ∈ visitedᶜ := by
        simp [Finset.mem_compl, h_vis]
      have hsubset : visitedᶜ.erase top ⊂ visitedᶜ := by
        constructor
        · intro x hx
          have : x ≠ top ∧ x ∈ visitedᶜ := by
            simpa [Finset.mem_erase] using hx
          exact this.2
        · intro h_eq
          have : top ∈ visitedᶜ.erase top := h_eq htop
          have hmem : top ≠ top ∧ top ∈ visitedᶜ := by
            simpa [Finset.mem_erase] using this
          exact hmem.1 rfl
      exact Finset.card_lt_card hsubset




/-- Run DFS from a single start vertex with an initially empty visited set. -/

def DFS_ConnectedComp (g : SimpleFinGraph V) (start : V) :=
  DFS_ConnectedCompAux V g [start] ∅

/-
  BFS_ConnectedCompAux implements breadth-first search using a queue (List V).
  At each step it dequeues the front. If already visited, it halts.
  If not visited, it enqueues unvisited neighbors at the back of the queue
  (FIFO order) and marks the front as visited.

  The key difference from DFS is the queue vs stack structure:
    DFS: newstack = nbrs ++ stack   (prepend — LIFO)
    BFS: newQueue = rest ++ nbrs    (append  — FIFO)

  Termination uses the same (visitedᶜ).card measure as DFS.
-/

def BFS_ConnectedCompAux (g : SimpleFinGraph V)
  (queue : List V)
  (visited : Finset V) :=
  match queue with
  | [] => (visited, queue)
  | top :: rest =>
      if h_vis : top ∈ visited then
        (visited, queue)
      else
        let nbrs := List.filter (fun w ↦ w ∈ g.adj top ∧ w ∉ visited) (FinEnum.toList V)
        let newQueue := rest ++ nbrs
        let newVis := visited ∪ {top}
        BFS_ConnectedCompAux g newQueue newVis
    termination_by (visitedᶜ).card
    decreasing_by
      simp_wf
      have htop : top ∈ visitedᶜ := by
        simp [Finset.mem_compl, h_vis]
      have hsubset : visitedᶜ.erase top ⊂ visitedᶜ := by
        constructor
        · intro x hx
          have : x ≠ top ∧ x ∈ visitedᶜ := by
            simpa [Finset.mem_erase] using hx
          exact this.2
        · intro h_eq
          have : top ∈ visitedᶜ.erase top := h_eq htop
          have hmem : top ≠ top ∧ top ∈ visitedᶜ := by
            simpa [Finset.mem_erase] using this
          exact hmem.1 rfl
      exact Finset.card_lt_card hsubset

/-- Run BFS from a single start vertex with an initially empty visited set. -/
def BFS_ConnectedComp (g : SimpleFinGraph V) (start : V) :=
  BFS_ConnectedCompAux V g [start] ∅

-- ============================================================
-- Final theorem (My contribution)
-- ============================================================

/-
  BFS_visited_grows is the first machine-checked correctness property for
  BFS_ConnectedCompAux in this codebase. It proves that the visited set is
  monotonically non-decreasing: any vertex marked as visited before a call
  remains visited after the call completes, regardless of what queue is passed.

  Formally: vis ⊆ (BFS_ConnectedCompAux V g q vis).1

  This is the foundational lemma for any further BFS correctness argument.
  For example, proving that BFS visits exactly the reachable vertices, or that
  BFS-assigned distances agree with SimpleGraph.dist, would each require this
  monotonicity result as a first step.

  PROOF STRATEGY:
  The proof uses strong induction on (visᶜ).card — the cardinality of the
  complement of the visited set. This is the same measure used to prove
  termination of BFS_ConnectedCompAux, and is necessary because simple
  structural induction on the queue q fails: BFS modifies the queue at each
  step (appending new neighbors), so the inductive hypothesis on the tail
  does not apply to the new queue passed in the recursive call.

  The induction has two main cases:

  Base case (n = 0): The complement is empty, so every vertex is already
  visited. If top ∉ vis the complement would be nonempty — contradiction.
  So top ∈ vis always, the function returns immediately, and vis ⊆ vis holds.

  Inductive step (n = k+1): Assume the result holds whenever the complement
  has cardinality k. Two subcases:
    - top ∈ vis: function returns immediately, vis ⊆ vis holds trivially.
    - top ∉ vis: the function recurses with newVis = vis ∪ {top}. The
      complement of newVis has cardinality k (since we added exactly one
      element to vis). By the inductive hypothesis applied to newVis,
      newVis ⊆ result. Since vis ⊆ vis ∪ {top} = newVis, transitivity
      of subset inclusion gives vis ⊆ result.

  The cardinality arithmetic uses Finset.card_erase_of_mem and omega.
-/

omit [Repr V] in
lemma BFS_visited_grows (g : SimpleFinGraph V) (q : List V) (vis : Finset V) :
    vis ⊆ (BFS_ConnectedCompAux V g q vis).1 := by
  have hIH : ∀ n : Nat, ∀ vis' : Finset V, ∀ q' : List V,
      (vis'ᶜ).card = n → vis' ⊆ (BFS_ConnectedCompAux V g q' vis').1 := by
    intro n
    induction n with
    | zero =>
        intro vis' q' hcard
        induction q' with
        | nil => simp [BFS_ConnectedCompAux]
        | cons top rest =>
            by_cases h_vis' : top ∈ vis'
            · simp [BFS_ConnectedCompAux, h_vis']
            · have hne : (vis'ᶜ).Nonempty := ⟨top, by simp [Finset.mem_compl, h_vis']⟩
              have hpos : 0 < (vis'ᶜ).card := by exact Finset.card_pos.mpr hne
              have : False := by linarith [hcard, hpos]
              exact this.elim
    | succ k ih =>
        intro vis' q' hcard
        induction q' with
        | nil => simp [BFS_ConnectedCompAux]
        | cons top rest =>
            by_cases h_vis' : top ∈ vis'
            · simp [BFS_ConnectedCompAux, h_vis']
            · have htop : top ∈ vis'ᶜ := by simp [Finset.mem_compl, h_vis']
              have hcomp : ((vis' ∪ {top})ᶜ) = vis'ᶜ.erase top := by
                ext x
                simp [Finset.mem_erase, Finset.mem_compl]
              have hnewcard : ((vis' ∪ {top})ᶜ).card = k := by
                have hcard' : (vis'ᶜ.erase top).card = (vis'ᶜ).card - 1 :=
                  Finset.card_erase_of_mem htop
                calc
                  ((vis' ∪ {top})ᶜ).card = (vis'ᶜ.erase top).card := by simpa [hcomp]
                  _ = (vis'ᶜ).card - 1 := hcard'
                  _ = k := by
                    simpa [hcard] using (Nat.add_sub_cancel k 1)
              have hunfold : BFS_ConnectedCompAux V g (top :: rest) vis' =
                  BFS_ConnectedCompAux V g (rest ++
                    List.filter (fun w => w ∈ g.adj top ∧ w ∉ vis') (FinEnum.toList V))
                    (vis' ∪ {top}) := by
                simp [BFS_ConnectedCompAux, h_vis']
              rw [hunfold]
              have := ih (vis' ∪ {top}) (rest ++
                List.filter (fun w => w ∈ g.adj top ∧ w ∉ vis') (FinEnum.toList V)) hnewcard
              exact (Finset.subset_union_left : vis' ⊆ vis' ∪ {top}).trans this
  exact hIH (visᶜ).card vis q rfl

-- Verify no sorry was used in the proof
#print axioms BFS_visited_grows

end DG
