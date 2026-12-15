-- Provenance: written 2026-11-25 by claude-opus-5-5, orchestrating session of the research lab run
-- for Tyler Orden. Tyler Orden did not write this file. It builds on Tyler's Lean project for
-- 30 <= k(6,3) <= 32 (files Erdos112/*.lean, copied unchanged) and on LabLean/K73.lean,
-- KQuad.lean, KQuad1.lean.
-- Added to this repository on 15 December 2026 (folder Erdos112/Quadratic/); no text below was changed except module names in import lines and the module-system header (`module`, `public import`, `@[expose] public section`) that the Palomar registry requires.
module

public import Erdos112.Quadratic.KQuad1

@[expose] public section

/-!
# `k(6,3) ≤ 31` from three finite computations

Track A2 established three statements about `{I_6, L_3}`-free oriented graphs by SAT computations
that Lean does not check:

* `K73.H2_ne8` (result R3, certified): on 31 vertices no vertex has degree 8;
* `H_ne9` (result R12): on 31 vertices no vertex has degree 9;
* `H_stage2` (result R6, stages 1 and 2): on 31 vertices some vertex has degree at most 9
  (equivalently: there is no such graph of minimum degree at least 10; the two-level gluing of
  PROOFS.md F5 to F19 runs over every graph in which all vertices have type (5,5), which is what
  minimum degree 10 forces).

This file checks in the kernel that they give `k(6,3) ≤ 31` (`k3_6_le_31`), using Tyler's
kernel-checked `k(5,3) ≤ 23` for the lower bound 8 on degrees (`K73.degree_ge8`).

It also restates the remaining hypothesis of `KQuad1` in the form the computations test, on 30
vertices: degree 7 excluded (`H30_ne7`, result R10, certified) and degree 8 excluded (`H30_ne8`,
the computation `n30deg8.py` over the 2,197 classes of 21-vertex graphs), and derives
`k(n,3) ≤ n² - n + 1` for every `n ≥ 6` from the five computational statements (`k3_le_quad1'`).
-/

namespace Erdos112

open scoped Classical

namespace K63

open K73 KQuad KQuad1

/-- R12: no `{I_6, L_3}`-free oriented graph on 31 vertices has a vertex of degree 9. -/
def H_ne9 : Prop := ∀ D : OGraph (Fin 31), D.Free 6 → ∀ v, degree D v ≠ 9

/-- R6 (stages 1 and 2): every `{I_6, L_3}`-free oriented graph on 31 vertices has a vertex of
degree at most 9. -/
def H_stage2 : Prop := ∀ D : OGraph (Fin 31), D.Free 6 → ∃ v, degree D v ≤ 9

/-- The three computations exclude every `{I_6, L_3}`-free oriented graph on 31 vertices. -/
theorem H31_of (h8 : H2_ne8) (h9 : H_ne9) (hs : H_stage2) : H31 := by
  intro D hD
  obtain ⟨v, hv⟩ := hs D hD
  have a := degree_ge8 D hD v
  have b := h8 D hD v
  have c := h9 D hD v
  omega

/-- **`k(6,3) ≤ 31`** from R3, R12 and R6. -/
theorem k3_6_le_31 (h8 : H2_ne8) (h9 : H_ne9) (hs : H_stage2) : k3 6 ≤ 31 :=
  k3_le_of_bound (bound_6_31_of_H31 (H31_of h8 h9 hs))

/-- In a `{I_6, L_3}`-free oriented graph on 30 vertices every degree is at least 7
(`|I(v)| ≤ 22` by Tyler's kernel-checked `k(5,3) ≤ 23`). -/
theorem degree_ge7_30 (D : OGraph (Fin 30)) (hD : D.Free 6) (v : Fin 30) : 7 ≤ degree D v := by
  have hS : D.NoIndep Finset.univ 6 := noIndep_univ hD
  have h1 := D.card_split (Finset.mem_univ v)
  have h4 := bound_5_23 _ D hD.1 _ (D.noIndep_nonN (Finset.mem_univ v) hS)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [degree_eq, D.deg_eq]
  omega

/-- R10 (certified): no `{I_6, L_3}`-free oriented graph on 30 vertices has a vertex of degree 7. -/
def H30_ne7 : Prop := ∀ D : OGraph (Fin 30), D.Free 6 → ∀ v, degree D v ≠ 7

/-- The degree-8 computation on 30 vertices: no vertex of degree 8. -/
def H30_ne8 : Prop := ∀ D : OGraph (Fin 30), D.Free 6 → ∀ v, degree D v ≠ 8

theorem H30_ge9_of (h7 : H30_ne7) (h8 : H30_ne8) : H30_ge9 := by
  intro D hD v
  have a := degree_ge7_30 D hD v
  have b := h7 D hD v
  have c := h8 D hD v
  omega

/-- `k(7,3) ≤ 43` from the five computational statements. -/
theorem k3_7_le_43' (h8 : H2_ne8) (h9 : H_ne9) (hs : H_stage2) (h7' : H30_ne7) (h8' : H30_ne8) :
    k3 7 ≤ 43 :=
  k3_7_le_43 (H31_of h8 h9 hs) (H30_ge9_of h7' h8')

/-- **`k(n,3) ≤ n² - n + 1` for every `n ≥ 6`** from the five computational statements. -/
theorem k3_le_quad1' (h8 : H2_ne8) (h9 : H_ne9) (hs : H_stage2) (h7' : H30_ne7) (h8' : H30_ne8)
    (n : ℕ) (hn : 6 ≤ n) : k3 n ≤ n * (n - 1) + 1 :=
  k3_le_quad1 (H31_of h8 h9 hs) (H30_ge9_of h7' h8') n hn

end K63

end Erdos112
