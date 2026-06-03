# DGAlgorithms — BFS Monotonicity Contribution
**Math 157A Final Project**

## Overview

This repository contains my contribution to the [DGAlgorithms](https://github.com/Shreyas4991/DGAlgorithms)
Lean 4 formalization project, which formalizes the textbook *Distributed Algorithms 2020*
by Juho Hirvonen and Jukka Suomela.

My original contribution is the lemma `BFS_visited_grows` in `Fingraph.lean`, which proves
that the visited set monotonically grows during BFS which states that no vertex is ever removed from the
visited set between recursive calls. This is the first machine-checked correctness property
proved for the BFS implementation in this codebase.

## My Contribution

**File:** `Fingraph.lean`
**Lemma:** `DG.BFS_visited_grows`

```lean
lemma BFS_visited_grows (g : SimpleFinGraph V) (q : List V) (vis : Finset V) :
    vis ⊆ (BFS_ConnectedCompAux V g q vis).1
```

Everything in `Fingraph.lean` above the comment `-- Final theorem` is pre-existing
work by the repository author (Shreyas Srinivas). However some parts of the code were altered to compile with my contribution. The lemma `BFS_visited_grows` and
its proof are my original contribution.

## Axioms Used

The proof depends only on standard Lean 4 / Mathlib axioms:
```
'DG.BFS_visited_grows' depends on axioms: [propext, Classical.choice, Quot.sound]
```
No `sorry` placeholders and no custom `axiom` declarations were used.

## Dependencies

This project requires Lean 4 and Mathlib. To set up:

1. Install `elan` (Lean version manager):
   ```bash
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   ```
2. Clone this repository:
   ```bash
   git clone https://github.com/Shreyas4991/DGAlgorithms
   cd DGAlgorithms
   ```
3. Fetch the Mathlib cache and build:
   ```bash
   lake exe cache get
   lake build
   ```
4. Open `DGAlgorithms/GraphTheory/Fingraph.lean` in VS Code with the Lean 4 extension.

**Lean toolchain:** `leanprover/lean4:v4.28.0` (see `lean-toolchain` in the root)

**Additional dependency:** `Batteries` (included via Mathlib's dependencies)

## Files Submitted

| File | Description |
|------|-------------|
| `Fingraph.lean` | Main Lean file containing my contribution |
| `GraphTheoryBasics.lean` | Formalization of Chapter 2 definitions and Exercises 2.1(a)(b)(c) |
| `final_essay.pdf` | Documentation component essay |
| `scope_changes.md` | Documentation of project scope changes |
| `README.md` | This file |

## Sources

- **DGAlgorithms repository:** https://github.com/Shreyas4991/DGAlgorithms (Shreyas Srinivas)
  — all code in `Fingraph.lean` above `-- Final theorem` is from this source
- **Hirvonen & Suomela, *Distributed Algorithms 2020*:** the textbook being formalized
- **Cormen, Leiserson, Rivest, Stein, *Introduction to Algorithms* (CLRS), Chapter 22:**
  reference for the BFS correctness argument
- **Kementzey, BSc thesis, VU Amsterdam (2021):**
  https://lean-forward.github.io/pubs/kementzey_bsc_thesis.pdf
  — prior Lean 4 BFS/DFS implementation without correctness proofs
- **Claude (Anthropic, claude.ai):** used for guidance on proof strategy, Lean 4 syntax,
  and LaTeX formatting throughout the project. All Lean proofs were verified independently
  in VS Code before submission.
- **GitHub Copilot:** used for code suggestions during proof development; all suggestions
  were verified with `#print axioms` before acceptance.
- **Mathlib4 documentation:** https://leanprover-community.github.io/mathlib4_docs
