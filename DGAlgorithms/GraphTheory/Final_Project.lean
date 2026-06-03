/-
  Math 157A — Final Project (Week 9 Code Submission)
  Title: Formalizing Graph Theory Basics from Distributed Algorithms (Hirvonen & Suomela)

  SETUP INSTRUCTIONS:
  This file is self-contained and requires only Mathlib. To compile in a fresh project:
    1. Create a new Lean 4 project: `lake new MyProject`
    2. Add Mathlib to your lakefile.toml:
         require mathlib from git
           "https://github.com/leanprover-community/mathlib4"
    3. Run `lake exe cache get` followed by `lake build`
    4. Place this file in the project and open it in VS Code.

  OVERVIEW:
  This file formalizes a fragment of Chapter 2 of "Distributed Algorithms 2020" by
  Juho Hirvonen and Jukka Suomela, working within the DGAlgorithms formalization project
  (github.com/Shreyas4991/DGAlgorithms). It defines the core graph-theoretic objects used
  in the textbook — independent sets, vertex covers, dominating sets, edge covers, and their
  minimal/maximal/minimum/maximum variants — and proves Exercises 2.1(a), 2.1(b), and 2.1(c),
  which establish a precise duality between independent sets and vertex covers under
  complementation.

  The key insight formalized here is that the complement of a vertex cover is an independent
  set and vice versa. This bijection respects the minimality/maximality and
  minimum/maximum properties, which are proved as separate theorems. All proofs work over
  a general finite simple graph G on vertex type V.
-/

import Mathlib

set_option linter.unusedSectionVars false

namespace DGAlgorithms
namespace SimpleGraph

variable (G : SimpleGraph V) [Fintype V] [DecidableEq V]

-- The edge set of G, abbreviated for convenience.
abbrev E (G : SimpleGraph V) := G.edgeSet

/-- A set I ⊆ V is an independent set if no two vertices in I are adjacent. -/
noncomputable def isIndepVertexSet (G : SimpleGraph V) (I : Finset V) :=
  ∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w

/-- An equivalent edge-based definition: I is independent iff every edge has
    at least one endpoint outside I. -/
noncomputable def isIndepVertexSet_edgeDef (G : SimpleGraph V) (I : Finset V) :=
  ∀ v w : V, G.Adj v w → ¬v ∈ I ∨ ¬ w ∈ I

/-- The two definitions of independence are equivalent. The vertex-based definition
    directly forbids edges within I, while the edge-based definition says every edge
    must exit I on at least one side. The proof uses `tauto` to handle the logical
    case splits after unfolding both definitions. -/
lemma test_equiv_lemma_ind [Fintype V] [DecidableEq V] : ∀ G : SimpleGraph V, ∀ I,
    isIndepVertexSet G I ↔ isIndepVertexSet_edgeDef G I := by
  intro G I
  constructor <;> simp_all [isIndepVertexSet, isIndepVertexSet_edgeDef]
  · intro h v w adjvw
    by_contra hcontra
    tauto
  · intro h v hvI w hwI hadj
    specialize h v w hadj
    cases h <;> tauto

/-- A set C ⊆ V is a vertex cover if every edge has at least one endpoint in C. -/
noncomputable def isVertexCover (G : SimpleGraph V) (C : Finset V) :=
  ∀ v w : V, G.Adj v w → v ∈ C ∨ w ∈ C

/-- A set C ⊆ V is a dominating set if every vertex is either in C or adjacent to
    some vertex in C. -/
noncomputable def isDominatingSet (G : SimpleGraph V) (C : Finset V) :=
  ∀ w : V, w ∈ C ∨ ∃ v ∈ C, G.Adj w v

/-- An edge cover is a subset of edges such that every vertex is incident to
    at least one edge in the cover. Unlike a vertex cover (which covers edges using
    vertices), an edge cover covers vertices using edges. -/
noncomputable def isEdgeCover (G : SimpleGraph V) (E' : Set (Sym2 V)) :=
  E' ⊆ E G ∧ ∀ v : V, ∃ e ∈ E', v ∈ e

/-- An edge dominating set is a subset E' of edges such that every edge not in E'
    shares at least one endpoint with some edge in E'. This is the edge analogue of
    a dominating set for vertices. -/
noncomputable def isEdgeDomSet (G : SimpleGraph V) (E' : Set (Sym2 V)) :=
  E' ⊆ E G ∧ ∀ e ∈ E G, e ∉ E' → ∃ e' ∈ E', ∃ v : V, v ∈ e' ∧ v ∈ e

/-
  The following four definitions capture the four optimality notions used throughout
  the textbook. "Minimal" and "maximal" are local notions (no proper subset/superset
  satisfies the predicate), while "minimum" and "maximum" are global (smallest/largest
  cardinality among all sets satisfying the predicate). These definitions are
  parameterized by an arbitrary predicate `Pred` on `Finset V`, making them reusable
  across independent sets, vertex covers, dominating sets, and any other set family.
-/

/-- X is a minimal set satisfying Pred if Pred X holds and no proper subset of X does. -/
noncomputable def isMinimalSet (Pred : Finset V → Prop) (X : Finset V) :=
  Pred X ∧ ∀ X' : Finset V, X' ⊂ X → ¬ Pred X'

/-- X is a maximal set satisfying Pred if Pred X holds and no proper superset of X does. -/
noncomputable def isMaximalSet (Pred : Finset V → Prop) (X : Finset V) :=
  Pred X ∧ ∀ X' : Finset V, X ⊂ X' → ¬ Pred X'

/-- A variant of maximality stated in terms of single-element insertions: X is maximal
    if inserting any element not already in X destroys the predicate. This is often
    easier to apply in practice than the strict-superset version. -/
noncomputable def isMaximalSet_noInsert (Pred : Finset V → Prop) (X : Finset V) :=
  Pred X ∧ ∀ v : V, v ∉ X → ¬ Pred (Insert.insert v X)

/-- X is a minimum set satisfying Pred if Pred X holds and every other set satisfying
    Pred has cardinality at least X.card. Equivalently, no set with strictly smaller
    cardinality satisfies Pred. -/
noncomputable def isMinimumSet (Pred : Finset V → Prop) (X : Finset V) :=
  Pred X ∧ ∀ X' : Finset V, X'.card < X.card → ¬ Pred X'

/-- X is a maximum set satisfying Pred if Pred X holds and every other set satisfying
    Pred has cardinality at most X.card. Equivalently, no set with strictly larger
    cardinality satisfies Pred. -/
noncomputable def isMaximumSet (Pred : Finset V → Prop) (X : Finset V) :=
  Pred X ∧ ∀ X' : Finset V, X'.card > X.card → ¬ Pred X'

/-
  The following shorthand definitions instantiate the generic optimality predicates
  for the specific set families used in Chapter 2 of the textbook. Each definition
  simply applies the corresponding optimality notion to the relevant graph predicate.
-/

/-- A maximal independent set: an independent set to which no vertex can be added
    while preserving independence. -/
noncomputable def isMaximalIndSet (G : SimpleGraph V) (I : Finset V) :=
  isMaximalSet (isIndepVertexSet G) I

/-- A minimal vertex cover: a vertex cover from which no vertex can be removed
    while still covering all edges. -/
noncomputable def isMinimalVC (G : SimpleGraph V) (C : Finset V) :=
  isMinimalSet (isVertexCover G) C

/-- A minimal dominating set: a dominating set from which no vertex can be removed
    while still dominating all vertices. -/
noncomputable def isMinimalDomSet (G : SimpleGraph V) (C : Finset V) :=
  isMinimalSet (isDominatingSet G) C

/-- A maximum independent set: an independent set of largest possible cardinality. -/
noncomputable def isMaximumIndSet (G : SimpleGraph V) (I : Finset V) :=
  isMaximumSet (isIndepVertexSet G) I

/-- A minimum vertex cover: a vertex cover of smallest possible cardinality. -/
noncomputable def isMinimumVC (G : SimpleGraph V) (C : Finset V) :=
  isMinimumSet (isVertexCover G) C

/-- A minimum dominating set: a dominating set of smallest possible cardinality. -/
noncomputable def isMinimumDomSet (G : SimpleGraph V) (C : Finset V) :=
  isMinimumSet (isDominatingSet G) C

/-- The insert-based maximality definition follows from the superset-based one.
    Any proper superset of X contains X plus at least one new element, so if every
    proper superset fails Pred, then in particular inserting any single element fails. -/
lemma isMaximalImpliesNoIns [Fintype V] [DecidableEq V] (Pred : Finset V → Prop) (X : Finset V) :
    isMaximalSet Pred X → isMaximalSet_noInsert Pred X := by
  simp [isMaximalSet, isMaximalSet_noInsert]
  intro predicate h_isMaximal
  constructor
  · exact predicate
  · intro v v_not_X
    specialize h_isMaximal (insert v X)
    have hsub : X ⊂ insert v X := Finset.ssubset_insert v_not_X
    exact h_isMaximal hsub

/-- A maximum set is also maximal: if no larger set satisfies Pred, then certainly
    no proper superset (which would have strictly greater cardinality) satisfies Pred.
    The proof extracts the strict cardinality inequality from the proper subset
    hypothesis using `Finset.card_lt_card`. -/
lemma maximum_implies_maximal [Fintype V] [DecidableEq V] (Pred : Finset V → Prop) (X : Finset V) :
    isMaximumSet Pred X → isMaximalSet Pred X := by
  intro h_maximum
  simp_all [isMaximumSet, isMaximalSet]
  cases h_maximum with
  | intro hpred hmax =>
    intro Y Y_sub Y_neq
    have : X.card < Y.card := Finset.card_lt_card Y_sub
    exact hmax Y this Y_neq

/-- A minimum set is also minimal: if no smaller set satisfies Pred, then certainly
    no proper subset (which would have strictly smaller cardinality) satisfies Pred. -/
lemma minimum_implies_minimal [Fintype V] [DecidableEq V] (Pred : Finset V → Prop) (X : Finset V) :
    isMinimumSet Pred X → isMinimalSet Pred X := by
  intro h_minimum
  simp_all [isMinimalSet, isMinimumSet]
  intro Y Y_sub
  cases h_minimum with
  | intro hpred hmin =>
    have : Y.card < X.card := Finset.card_lt_card Y_sub
    exact hmin Y this

/-
  The following five lemmas are auxiliary facts about Finset complements. They
  establish that complementation reverses subset inclusion, strict subset inclusion,
  and cardinality inequalities. These facts are used in the proofs of the main
  theorems to translate between properties of a set C and properties of its
  complement Cᶜ. Although these results feel obvious, Mathlib does not provide
  them in exactly this form, so they are proved here from first principles.
-/

/-- Complementation reverses subset inclusion: if Cᶜ ⊆ Y then Yᶜ ⊆ C. -/
lemma Finset_compl_sub [Fintype α] [DecidableEq α] (Y C : Finset α)
    : Cᶜ ⊆ Y → Yᶜ ⊆ C := by
  simp [Finset.subset_iff]
  intro h x x_notin_Y
  by_contra h'
  exact x_notin_Y (h h')

/-- Complementation reverses strict subset inclusion: if Cᶜ ⊊ Y then Yᶜ ⊊ C.
    The proof handles the two components of strict inclusion (subset and non-equality)
    separately, using `Finset_compl_sub` for the subset direction. -/
lemma Finset_compl_ssub [Fintype α] [DecidableEq α] (Y C : Finset α)
    : Cᶜ ⊂ Y → Yᶜ ⊂ C := by
  intro h
  cases h with
  | intro left right =>
    constructor
    · exact Finset_compl_sub Y C left
    · by_contra h'
      have h'' : Y ⊆ Cᶜ := by
        have : C = Cᶜᶜ := by rw [compl_compl]
        rw [this] at h'
        apply Finset_compl_sub at h'
        rw [compl_compl] at h'
        exact h'
      exact right h''

/-- If Y ⊊ C then Cᶜ ⊊ Yᶜ: strict subset inclusion is reversed by complementation
    in both directions. This lemma handles the direction opposite to `Finset_compl_ssub`
    and is needed for the proof of Exercise 2.1(b). -/
lemma Finset_compl_compl_sub [Fintype α] [DecidableEq α] (Y C : Finset α)
    : Y ⊂ C → Cᶜ ⊂ Yᶜ := by
  intro h
  cases h with
  | intro hsub hne =>
    constructor
    · intro x hx
      have hxC : x ∉ C := by
        simpa [Finset.mem_compl] using hx
      by_contra hxy
      have hxy' : x ∈ Y := by
        simpa [Finset.mem_compl] using hxy
      exact hxC (hsub hxy')
    · intro hsubset
      have hCsubsetY : C ⊆ Y := by
        intro x hxC
        by_contra hxY
        have hxYc : x ∈ Yᶜ := by
          simpa [Finset.mem_compl] using hxY
        have hxCc : x ∉ C := by
          simpa [Finset.mem_compl] using (hsubset hxYc)
        exact hxCc hxC
      exact hne hCsubsetY

/-- Complementation reverses strict cardinality inequalities in one direction:
    if Cᶜ has fewer elements than Y, then Yᶜ has fewer elements than C.
    The proof uses `Finset.card_compl` to rewrite complement cardinalities in terms
    of `Fintype.card` and then applies `omega` to handle the arithmetic. -/
lemma Finset_compl_card [Fintype α] [DecidableEq α] (Y C : Finset α)
    : Cᶜ.card < Y.card → Yᶜ.card < C.card := by
  intro hcard
  have univ₁ : Y.card ≤ Fintype.card α := Finset.card_le_univ Y
  rw [Finset.card_compl] at *
  omega

/-- Complementation reverses strict cardinality inequalities in the other direction:
    if C has fewer elements than Y, then Yᶜ has fewer elements than Cᶜ. -/
lemma Finset_compl_compl_card [Fintype α] [DecidableEq α] (Y C : Finset α)
    : C.card < Y.card → Yᶜ.card < Cᶜ.card := by
  intro hcard
  apply Finset_compl_card
  rw [compl_compl]
  exact hcard

/-
  MAIN RESULTS — Exercises 2.1(a), 2.1(b), 2.1(c)

  These three theorems formalize the complement duality between independent sets and
  vertex covers, as stated in Exercise 2.1 of Hirvonen & Suomela. The proofs proceed
  by rewriting using `VC_complement_indep` (the foundational duality from part (a))
  and applying the auxiliary complement lemmas to transfer properties between a set
  and its complement. Together they show that the complement map C ↦ Cᶜ is a
  structure-preserving bijection between vertex covers and independent sets that
  respects all four optimality notions.
-/

/-- Exercise 2.1(a): C is a vertex cover if and only if its complement Cᶜ is an
    independent set. This is the foundational duality: an edge is covered by C iff
    it has no endpoint in Cᶜ, which is exactly the independence condition on Cᶜ.
    The proof unfolds both definitions and uses `tauto` to close the logical goals. -/
theorem VC_complement_indep (G : SimpleGraph V) (C : Finset V) :
    isVertexCover G C ↔ isIndepVertexSet G Cᶜ := by
  constructor <;> simp_all [isVertexCover, isIndepVertexSet]
  · intro hVC v v_not_C w w_not_C adj_vw
    specialize hVC v w adj_vw
    tauto
  · intro hIndep v w adj_vw
    by_contra h_C
    tauto

/-- Exercise 2.1(b): C is a minimal vertex cover if and only if Cᶜ is a maximal
    independent set. Minimality of C means no proper subset of C covers all edges;
    by the complement duality, this is equivalent to no proper superset of Cᶜ being
    independent — exactly maximality of Cᶜ. The proof rewrites along
    `VC_complement_indep` and applies `Finset_compl_ssub` and `Finset_compl_compl_sub`
    to transfer the subset conditions across the complement. -/
theorem minimal_VC_complement_maximal_indep (C : Finset V) :
    isMinimalVC G C ↔ isMaximalIndSet G Cᶜ := by
  simp [isMinimalVC, isMaximalIndSet, isMinimalSet, isMaximalSet]
  constructor
  · rintro ⟨isVC, isMinVC⟩
    constructor
    · rwa [VC_complement_indep G C] at isVC
    · intro Y Ysub
      specialize isMinVC Yᶜ (Finset_compl_ssub Y C Ysub)
      rw [VC_complement_indep G Yᶜ, compl_compl] at isMinVC
      exact isMinVC
  · rintro ⟨hIndep, hMaxIndep⟩
    constructor
    · rwa [VC_complement_indep G C]
    · intro Y Y_sub
      specialize hMaxIndep Yᶜ (Finset_compl_compl_sub Y C Y_sub)
      rwa [VC_complement_indep]

/-- Exercise 2.1(c): C is a minimum vertex cover if and only if Cᶜ is a maximum
    independent set. This extends (b) from local to global optimality: the smallest
    vertex cover corresponds to the largest independent set under complementation.
    The proof applies `Finset_compl_card` and `Finset_compl_compl_card` to translate
    cardinality comparisons between C and Cᶜ, then rewrites using `VC_complement_indep`
    to complete both directions. -/
theorem minimum_VC_complement_maximum_indep (C : Finset V) :
    isMinimumVC G C ↔ isMaximumIndSet G Cᶜ := by
  simp [isMinimumVC, isMaximumIndSet, isMinimumSet, isMaximumSet]
  constructor
  · rintro ⟨VC, minVC⟩
    constructor
    · rwa [VC_complement_indep G C] at VC
    · intro Y Ycard
      specialize minVC Yᶜ (Finset_compl_card Y C Ycard)
      rwa [VC_complement_indep G Yᶜ, compl_compl] at minVC
  · rintro ⟨Ind, maxInd⟩
    constructor
    · rwa [VC_complement_indep G C]
    · intro Y Ycard
      apply Finset_compl_compl_card at Ycard
      specialize maxInd Yᶜ Ycard
      rwa [VC_complement_indep]

end SimpleGraph
end DGAlgorithms
