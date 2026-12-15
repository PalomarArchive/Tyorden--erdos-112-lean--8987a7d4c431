module

public import Mathlib

@[expose] public section

/-!
# Challenge: `k(n,3) ≤ n² - n + 1` for every `n ≥ 6`, from five finite statements

This file is the whole statement. It imports only Mathlib. The proof is in `Solution.lean`
and the folders `Erdos112/` and `Erdos112/Quadratic/`; `comparator-quadratic.json` names the one
compared theorem, `Erdos112.K63.k3_le_quad1'`.

**This is a conditional theorem.** It does not prove the bound outright. It proves that five
finite statements about oriented graphs on 31 and on 30 vertices imply the bound. The five
statements are explicit hypotheses of the theorem, and Lean does not check them. They come
from computer searches (SAT computations) described in Section 4 of the note T. S. Orden,
"The oriented Ramsey numbers k(n,3) are at most n² - n + 1 for n ≥ 6", 15 December 2026,
https://doi.org/10.5281/zenodo.25228578. That note is computer-assisted and not peer reviewed.

## What is stated

Erdős and Rado asked for `k(n,m)`: the least `k` such that every directed graph on `k`
vertices has `n` vertices with no arc between any two of them, or a transitive tournament on
`m` vertices (Erdős Problem #112). Here `m = 3`. Directed graphs are taken to be oriented
graphs (no loops, at most one arc between two vertices), and a transitive tournament on 3
vertices is a transitive triangle: `x → y`, `y → z`, `x → z`. `k3 n` below is `k(n,3)`.

Call an oriented graph *free* if it has no transitive triangle and no 6 independent vertices
(`D.Free 6`), and let the degree of a vertex be the number of vertices joined to it by an arc
in either direction. The five hypotheses are:

* `H2_ne8`: no free oriented graph on 31 vertices has a vertex of degree 8;
* `H_ne9`: no free oriented graph on 31 vertices has a vertex of degree 9;
* `H_stage2`: every free oriented graph on 31 vertices has a vertex of degree at most 9;
* `H30_ne7`: no free oriented graph on 30 vertices has a vertex of degree 7;
* `H30_ne8`: no free oriented graph on 30 vertices has a vertex of degree 8.

The theorem `k3_le_quad1'` says: if all five hold, then `k(n,3) ≤ n(n-1) + 1 = n² - n + 1`
for every `n ≥ 6`. For comparison: Ihringer, Rajendraprasad and Weinert (Discrete Math. 344
(2021) 112268) proved `k(n,3) ≤ n² - n + 3`; this repository proves `k(6,3) ≤ 32` with no
hypothesis; `k(n,3) ≤ n² - n + 2` was announced by others on 1 December 2026, unrefereed. The
note cited above gives the references and the dates.

## Notes for the reader

* Taken together, the three hypotheses on 31 vertices say that there is no free oriented graph
  on 31 vertices: every degree in such a graph is between 8 and 10 (by `k(5,3) ≤ 23`, proved
  in this repository), so excluding 8 and 9 and asking for a vertex of degree at most 9 leaves
  nothing. They are stated in this split form because that is the form the computations test.
* The two hypotheses on 30 vertices have content only if a free oriented graph on 30 vertices
  exists, and that is open. With the bound `k(5,3) ≤ 23` they say that every degree in such a
  graph is at least 9.
* `n * (n - 1)` uses subtraction on natural numbers; since `n ≥ 6` it is the usual `n(n-1)`.
* `k3` is defined with `sInf` on the natural numbers, which returns `0` for an empty set. An
  upper bound `k3 n ≤ N` is proved by showing that `N` lies in the set, so it is not vacuous.
* The definitions `OGraph`, `OGraph.adj`, `OGraph.IsIndep`, `OGraph.HasTT`, `OGraph.Free` and
  `k3` are word for word those of `Erdos112/Defs.lean`, docstrings included; there, "paper"
  means T. S. Orden, "New bounds on the Erdős-Rado number k(6,3)", whose definitions these are.
  The definitions of `K73.degree` and `K73.H2_ne8` are word for word those of
  `Erdos112/Quadratic/K73.lean`, and those of the other four hypotheses those of
  `Erdos112/Quadratic/K63.lean`. The docstrings of the five hypotheses here name the
  statements (C4) to (C8) of the note cited above instead of the labels of the files.
* The only axioms the proof uses are `propext`, `Quot.sound` and `Classical.choice`.
-/

namespace Erdos112

/-- An oriented graph on the vertex type `V` (paper, Section 1, first sentence): a directed
graph with no loops and at most one arc between any two vertices. `arc x y` is the paper's
`x → y`. The single axiom `asymm` gives both conditions (take `y = x` for "no loops"). -/
structure OGraph (V : Type) where
  arc : V → V → Prop
  asymm : ∀ x y, arc x y → ¬ arc y x

namespace OGraph

variable {V : Type} (D : OGraph V)

/-- Two vertices are adjacent if there is an arc between them in either direction
(paper, Section 2, first paragraph). -/
def adj (x y : V) : Prop := D.arc x y ∨ D.arc y x

/-- A set of vertices is independent if no two of its members are adjacent
(paper, Section 2, first paragraph). Stated with arcs: no arc from a member to a member. -/
def IsIndep (T : Finset V) : Prop := ∀ x ∈ T, ∀ y ∈ T, ¬ D.arc x y

/-- The graph contains a transitive triangle: vertices `x, y, z` with
`x → y`, `y → z` and `x → z` (paper, Section 2, first paragraph). -/
def HasTT : Prop := ∃ x y z, D.arc x y ∧ D.arc y z ∧ D.arc x z

/-- `D.Free n` is the paper's "`{I_n, L_3}`-free" (Section 2, second paragraph):
no transitive triangle and no independent set of `n` vertices. -/
def Free (n : ℕ) : Prop := ¬ D.HasTT ∧ ∀ T : Finset V, D.IsIndep T → T.card ≠ n

end OGraph

/-- The Erdős-Rado number `k(n,3)` (paper, Section 1 and Section 2, second paragraph):
the least `k` such that no `{I_n, L_3}`-free oriented graph on `k` vertices exists, that is,
every oriented graph on `k` vertices has an independent set of `n` vertices or a transitive
triangle. Vertices are `Fin k = {0, ..., k-1}`. (If no such `k` existed, `sInf` would return
`0`; the theorems in `Main.lean` show the set is not empty for `n = 6`.) -/
noncomputable def k3 (n : ℕ) : ℕ := sInf {k | ∀ D : OGraph (Fin k), ¬ D.Free n}

open scoped Classical

namespace K73

/-- The degree of `v` in an oriented graph on a finite vertex type: the number of vertices
joined to `v` by an arc in either direction (out-degree plus in-degree). -/
noncomputable def degree {V : Type} [Fintype V] (D : OGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.adj v w)).card

/-- Statement (C6) of the note: no `{I_6, L_3}`-free oriented graph on 31 vertices has a
vertex of degree 8. A hypothesis of the theorem below; Lean does not check it. -/
def H2_ne8 : Prop := ∀ D : OGraph (Fin 31), D.Free 6 → ∀ v, degree D v ≠ 8

end K73

namespace K63

open K73

/-- Statement (C7) of the note: no `{I_6, L_3}`-free oriented graph on 31 vertices has a
vertex of degree 9. A hypothesis of the theorem below; Lean does not check it. -/
def H_ne9 : Prop := ∀ D : OGraph (Fin 31), D.Free 6 → ∀ v, degree D v ≠ 9

/-- Statement (C8) of the note, in the form the theorem uses: every `{I_6, L_3}`-free oriented
graph on 31 vertices has a vertex of degree at most 9. (The note states (C8) as: no such graph
has every vertex of type (5,5); since every degree is at most 10, and a vertex of degree 10 has
5 out-neighbours and 5 in-neighbours, the two forms agree.) A hypothesis of the theorem
below; Lean does not check it. -/
def H_stage2 : Prop := ∀ D : OGraph (Fin 31), D.Free 6 → ∃ v, degree D v ≤ 9

/-- Statement (C4) of the note: no `{I_6, L_3}`-free oriented graph on 30 vertices has a
vertex of degree 7. A hypothesis of the theorem below; Lean does not check it. -/
def H30_ne7 : Prop := ∀ D : OGraph (Fin 30), D.Free 6 → ∀ v, degree D v ≠ 7

/-- Statement (C5) of the note: no `{I_6, L_3}`-free oriented graph on 30 vertices has a
vertex of degree 8. A hypothesis of the theorem below; Lean does not check it. -/
def H30_ne8 : Prop := ∀ D : OGraph (Fin 30), D.Free 6 → ∀ v, degree D v ≠ 8

/-- **`k(n,3) ≤ n² - n + 1` for every `n ≥ 6`, from the five finite statements above**
(conditional: the five hypotheses come from computer searches that Lean does not check). -/
theorem k3_le_quad1' (h8 : H2_ne8) (h9 : H_ne9) (hs : H_stage2) (h7' : H30_ne7) (h8' : H30_ne8)
    (n : ℕ) (hn : 6 ≤ n) : k3 n ≤ n * (n - 1) + 1 := by
  sorry

end K63

end Erdos112
