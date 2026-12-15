-- Provenance: written 2026-11-24 by claude-opus-5-5, orchestrating session of the research lab run
-- for Tyler Orden. Tyler Orden did not write this file. It builds on Tyler's Lean project for
-- 30 <= k(6,3) <= 32 (files Erdos112/*.lean, copied unchanged) and on LabLean/K73.lean, KQuad.lean.
-- Added to this repository on 15 December 2026 (folder Erdos112/Quadratic/); no text below was changed except module names in import lines and the module-system header (`module`, `public import`, `@[expose] public section`) that the Palomar registry requires.
module

public import Erdos112.Quadratic.KQuad

@[expose] public section

/-!
# A conditional sharpening: `k(n,3) ≤ n² - n + 1` for every `n ≥ 6`

This file proves, in the Lean kernel, that two finite statements about `{I_6, L_3}`-free oriented
graphs would give `k(n,3) ≤ n² - n + 1` for all `n ≥ 6` (two below the bound of Ihringer,
Rajendraprasad and Weinert):

* `H31`: there is no `{I_6, L_3}`-free oriented graph on 31 vertices (that is, `k(6,3) ≤ 31`;
  track A2's stage 2 of the 31-vertex case decides it);
* `H30_ge9`: every `{I_6, L_3}`-free oriented graph on 30 vertices has minimum degree at least 9
  (track A2: degree 7 is excluded, certified, result R10; degree 8 is the computation
  `n30deg8.py` over the 21-vertex classification).

Base case `k(7,3) ≤ 43`: in an `{I_7, L_3}`-free set of 43 vertices every vertex has type (6,6) and
`X = I(v)` has 30 vertices, so `2 e(X) ≤ 12 * 30 - 2 * 2 * (30 - 6) = 264`, while `H30_ge9` gives
`2 e(X) ≥ 270` (`KQuad.step_core` with `n = 5`, `m = 30`, `L = 270`: `384 < 390`). The induction step
for an improvement by two holds for `n ≥ 5` (`m = n² + n > 4(n + 1)`).

Nothing here is claimed unconditionally: both hypotheses are open at the time of writing.
-/

namespace Erdos112

open scoped Classical

namespace KQuad1

open K73 KQuad

/-- `k(6,3) ≤ 31`, as the nonexistence of an `{I_6, L_3}`-free oriented graph on 31 vertices. -/
def H31 : Prop := ∀ D : OGraph (Fin 31), ¬ D.Free 6

/-- Every `{I_6, L_3}`-free oriented graph on 30 vertices has all degrees at least 9. -/
def H30_ge9 : Prop := ∀ D : OGraph (Fin 30), D.Free 6 → ∀ v, 9 ≤ degree D v

theorem bound_6_31_of_H31 (h : H31) : Bound 6 31 := by
  apply bound_of_exact
  intro V D hTT S hS hc
  have e : Fin 31 ≃ S := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  exact h (comap D (fun j => (e j).1))
    (comap_free D hTT hS _ (fun a b h => e.injective (Subtype.ext h)) (fun j => (e j).2))

/-- `H30_ge9` transported to a 30-vertex set inside any oriented graph: `2 e(X) ≥ 270`. -/
theorem bigE30_of_H30 (h : H30_ge9) : ∀ (V : Type) (D : OGraph V), ¬ D.HasTT → ∀ X : Finset V,
    D.NoIndep X (5 + 1) → X.card = 30 → 270 ≤ D.E X X := by
  intro V D hTT X hX hc
  have e : Fin 30 ≃ X := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  have hmin : ∀ x ∈ X, 9 ≤ D.deg X x := by
    intro x hx
    have h9 := h (comap D (fun j => (e j).1))
      (comap_free D hTT hX _ (fun a b h => e.injective (Subtype.ext h)) (fun j => (e j).2))
      (e.symm ⟨x, hx⟩)
    rw [degree_comap] at h9
    simpa using h9
  have hs := le_sum_of_le (s := X) (f := fun x => D.deg X x) hmin
  rw [hc] at hs
  have : 30 * 9 ≤ D.E X X := hs
  omega

/-- **Base case `k(7,3) ≤ 43`** (relative form) from `k(6,3) ≤ 31` and `H30_ge9`. -/
theorem bound_7_43 (h6 : Bound 6 31) (h30 : H30_ge9) : Bound 7 43 := by
  have h := step_core (n := 5) (m := 30) (L := 270) (by simpa using h6) (bigE30_of_H30 h30)
    (by norm_num)
  simpa using h

/-- **Induction step for an improvement by two**, for `n = j + 1 ≥ 5`:
`Bound (j+1) ((j+1) j + 1)` and `Bound (j+2) ((j+2)(j+1) + 1)` give
`Bound (j+3) ((j+3)(j+2) + 1)`. -/
theorem step1 {j : ℕ} (hj : 4 ≤ j) (hA : Bound (j + 1) ((j + 1) * j + 1))
    (hB : Bound (j + 2) ((j + 2) * (j + 1) + 1)) :
    Bound (j + 3) ((j + 3) * (j + 2) + 1) := by
  have hA' : Bound (j + 1) (((j + 1) * j) + 1) := hA
  have hB' : Bound ((j + 1) + 1) (((j + 2) * (j + 1)) + 1) := by
    simpa [add_assoc] using hB
  have hd : (2 * j + 1) + ((j + 1) * j) + 1 = (j + 2) * (j + 1) := by ring
  have hE := bigE_of_bound (n := j + 1) hA' hd
  have hineq : ((j + 2) * (j + 1)) * (2 * (j + 1) + 2) + 4 * ((j + 1) + 1)
      < ((j + 2) * (j + 1)) * (2 * j + 1) + 4 * ((j + 2) * (j + 1)) := by
    nlinarith
  have h := step_core (n := j + 1) hB' hE hineq
  have e : 2 * (j + 1) + 3 + ((j + 2) * (j + 1)) = (j + 3) * (j + 2) + 1 := by ring
  have e2 : j + 1 + 2 = j + 3 := by ring
  rw [e, e2] at h
  exact h

/-- **Conditional: `k(n,3) ≤ n² - n + 1` for every `n ≥ 6`** (relative form, `n = j + 1`, `j ≥ 5`),
from `Bound 6 31` and `Bound 7 43`. -/
theorem bound_quad1_of (h6 : Bound 6 31) (h7 : Bound 7 43) :
    ∀ j, 5 ≤ j → Bound (j + 1) ((j + 1) * j + 1) := by
  have pair : ∀ i, Bound (i + 6) ((i + 6) * (i + 5) + 1) ∧
      Bound (i + 7) ((i + 7) * (i + 6) + 1) := by
    intro i
    induction i with
    | zero => exact ⟨by simpa using h6, by simpa using h7⟩
    | succ i ih =>
      refine ⟨by simpa [add_assoc] using ih.2, ?_⟩
      have h := step1 (j := i + 5) (by omega) (by simpa [add_assoc] using ih.1)
        (by simpa [add_assoc] using ih.2)
      have e : i + 5 + 3 = i + 1 + 7 := by ring
      have e2 : i + 5 + 2 = i + 1 + 6 := by ring
      rw [e, e2] at h
      exact h
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 5 := ⟨j - 5, by omega⟩
  have h := (pair i).1
  have e : i + 5 + 1 = i + 6 := by ring
  rw [e]
  exact h

/-- **Main conditional theorem**: `H31` and `H30_ge9` give `k3 n ≤ n (n - 1) + 1` for all `n ≥ 6`. -/
theorem k3_le_quad1 (h31 : H31) (h30 : H30_ge9) (n : ℕ) (hn : 6 ≤ n) :
    k3 n ≤ n * (n - 1) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have h6 := bound_6_31_of_H31 h31
  have := k3_le_of_bound (bound_quad1_of h6 (bound_7_43 h6 h30) j (by omega))
  simpa using this

/-- In particular `k(7,3) ≤ 43` under the same two hypotheses. -/
theorem k3_7_le_43 (h31 : H31) (h30 : H30_ge9) : k3 7 ≤ 43 :=
  k3_le_of_bound (bound_7_43 (bound_6_31_of_H31 h31) h30)

end KQuad1

end Erdos112
