-- Provenance: written 2026-11-24 by claude-opus-5-5, orchestrating session of the research lab run
-- for Tyler Orden. Tyler Orden did not write this file. It builds on Tyler's Lean project for
-- 30 <= k(6,3) <= 32 (files Erdos112/*.lean, copied unchanged) and on LabLean/K73.lean.
-- Added to this repository on 15 December 2026 (folder Erdos112/Quadratic/); no text below was changed except module names in import lines and the module-system header (`module`, `public import`, `@[expose] public section`) that the Palomar registry requires.
module

public import Erdos112.Quadratic.K73

@[expose] public section

/-!
# `k(n,3) ≤ n² - n + 2` for every `n ≥ 6`, from `k(6,3) ≤ 32` and `k(7,3) ≤ 44`

Tyler's manuscript (Remark "Seven independent vertices") says: "We do not know whether
k(n,3) ≤ n² - n + 2 holds for all n ≥ 6." This file shows that it does, given the two base
cases: `k(6,3) ≤ 32` (Tyler's kernel-checked `bound_6_32`) and `k(7,3) ≤ 44` (track A2, from
result R3, "no vertex of degree 8 in an {I_6, L_3}-free oriented graph on 31 vertices", which
is certified by SAT with DRAT proofs and enters here as the hypothesis `H2_ne8`).

The induction step is the counting argument of Ihringer, Rajendraprasad and Weinert
(arXiv:1707.09556, Proposition 3.4) moved down by one. Let `D` have no transitive triangle and
let `S` be a set of `(n+2)(n+1) + 2` vertices with no independent `(n+2)`-set. For `v ∈ S`,
`N⁺(v)` and `N⁻(v)` are independent, so they have at most `n + 1` vertices each, and `I(v)` has
no independent `(n+1)`-set, so (by the bound for `n + 1`) at most `(n+1)n + 1` vertices. The three
parts and `v` make up `S`, so every vertex has out- and in-degree exactly `n + 1` and
`m = |I(v)| = (n+1)n + 1`. Inside `X = I(v)` the non-neighbours of a vertex have no independent
`n`-set, so (by the bound for `n`) at most `n(n-1) + 1` of them, and every vertex of `X` has
degree at least `d = 2n - 1` inside `X`. The degree sum over `X` gives
`m (2n + 2) = e(N⁺(v), X) + e(N⁻(v), X) + 2 e(X) ≥ 2(2m - 2(n+1)) + m d`
(Lemma 3(a), Tyler's `count_a`), which is false as soon as `m > 4(n+1)`, i.e. `n ≥ 4`.

Main results (namespace `Erdos112.KQuad`):
* `step_core`: the counting step with numeric parameters (relative form `Bound`).
* `step`: `Bound n (n(n-1)+2)` and `Bound (n+1) ((n+1)n+2)` give `Bound (n+2) ((n+2)(n+1)+2)`
  for `n ≥ 4` (stated with `n = j + 1`).
* `bound_7_44_of_ne8`: R3 (`H2_ne8`) gives the relative form `Bound 7 44`.
* `bound_quad_of_ne8`: R3 gives `Bound n (n(n-1)+2)` for every `n ≥ 6`.
* `k3_le_quad_of_ne8`: R3 gives `k3 n ≤ n(n-1) + 2` for every `n ≥ 6`.
-/

namespace Erdos112

open scoped Classical

namespace KQuad

open K73

/-- The counting step with numeric parameters. If no vertex set with no independent `(n+1)`-set
has `m + 1` vertices, and every `m`-vertex set `X` with no independent `(n+1)`-set has
`2 e(X) ≥ L`, and `m (2n+2) + 4(n+1) < L + 4m`, then no vertex set with no independent
`(n+2)`-set has `2n + 3 + m` vertices. -/
theorem step_core {n m L : ℕ} (hB : Bound (n + 1) (m + 1))
    (hE : ∀ (V : Type) (D : OGraph V), ¬ D.HasTT → ∀ X : Finset V, D.NoIndep X (n + 1) →
      X.card = m → L ≤ D.E X X)
    (hineq : m * (2 * n + 2) + 4 * (n + 1) < L + 4 * m) :
    Bound (n + 2) (2 * n + 3 + m) := by
  apply bound_of_exact
  intro V D hTT S hS hc
  -- every vertex of S has n+1 out-neighbours, n+1 in-neighbours and m non-neighbours in S
  have key : ∀ v ∈ S, (D.outN S v).card = n + 1 ∧ (D.inN S v).card = n + 1 ∧
      (D.nonN S v).card = m := by
    intro v hv
    have h1 := D.card_split hv
    have h2 := D.card_outN_lt hTT hS v
    have h3 := D.card_inN_lt hTT hS v
    have h4 := hB V D hTT _ (D.noIndep_nonN hv hS)
    omega
  have hdeg : ∀ x ∈ S, D.deg S x = 2 * n + 2 := by
    intro x hx
    rw [D.deg_eq]
    have := key x hx
    omega
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  obtain ⟨v, hv⟩ := hne
  obtain ⟨hout, hin, hX⟩ := key v hv
  -- degree sum over X = I(v)
  have hsum := D.degsum hv
  have hL : ∑ c ∈ D.nonN S v, D.deg S c = m * (2 * n + 2) := by
    rw [Finset.sum_congr rfl (fun c hc => hdeg c (D.nonN_subset S v hc)), Finset.sum_const, hX,
      smul_eq_mul]
  -- Lemma 3(a) (Tyler's count_a): e(N^±(v), X) ≥ 2|X| - 2(n+1)
  have hEo := D.count_a hTT hS (D.outN_subset _ v) (D.nonN_subset _ v) (D.indep_outN hTT _ v)
    (D.disjoint_outN_nonN _ v) (by omega)
  have hEi := D.count_a hTT hS (D.inN_subset _ v) (D.nonN_subset _ v) (D.indep_inN hTT _ v)
    (D.disjoint_inN_nonN _ v) (by omega)
  -- the hypothesis on X = I(v)
  have hXX := hE V D hTT _ (D.noIndep_nonN hv hS) hX
  rw [hX, hout] at hEo
  rw [hX, hin] at hEi
  generalize m * (2 * n + 2) = P at hL hineq
  omega

/-- The minimum-degree form of the hypothesis `hE` of `step_core`: if no vertex set with no
independent `n`-set has `a + 1` vertices, then in an `m`-vertex set with no independent
`(n+1)`-set every vertex has at least `d = m - 1 - a` neighbours, so `2 e(X) ≥ m d`. -/
theorem bigE_of_bound {n a m d : ℕ} (hA : Bound n (a + 1)) (hd : d + a + 1 = m) :
    ∀ (V : Type) (D : OGraph V), ¬ D.HasTT → ∀ X : Finset V, D.NoIndep X (n + 1) →
      X.card = m → m * d ≤ D.E X X := by
  intro V D hTT X hXn hc
  have hmin : ∀ x ∈ X, d ≤ D.deg X x := by
    intro x hx
    have h1 := D.card_split hx
    have h4 := hA V D hTT _ (D.noIndep_nonN hx hXn)
    rw [D.deg_eq]
    omega
  have h := le_sum_of_le (s := X) (f := fun x => D.deg X x) hmin
  rw [hc] at h
  exact h

/-- **The induction step**, for `n = j + 1 ≥ 4`: `Bound (j+1) ((j+1) j + 2)` and
`Bound (j+2) ((j+2)(j+1) + 2)` give `Bound (j+3) ((j+3)(j+2) + 2)`. -/
theorem step {j : ℕ} (hj : 3 ≤ j) (hA : Bound (j + 1) ((j + 1) * j + 2))
    (hB : Bound (j + 2) ((j + 2) * (j + 1) + 2)) :
    Bound (j + 3) ((j + 3) * (j + 2) + 2) := by
  have hA' : Bound (j + 1) (((j + 1) * j + 1) + 1) := by
    simpa [add_assoc] using hA
  have hB' : Bound ((j + 1) + 1) (((j + 2) * (j + 1) + 1) + 1) := by
    simpa [add_assoc] using hB
  have hd : (2 * j + 1) + ((j + 1) * j + 1) + 1 = (j + 2) * (j + 1) + 1 := by ring
  have hE := bigE_of_bound (n := j + 1) hA' hd
  have hineq : ((j + 2) * (j + 1) + 1) * (2 * (j + 1) + 2) + 4 * ((j + 1) + 1)
      < ((j + 2) * (j + 1) + 1) * (2 * j + 1) + 4 * ((j + 2) * (j + 1) + 1) := by
    nlinarith
  have h := step_core (n := j + 1) hB' hE hineq
  have e : 2 * (j + 1) + 3 + ((j + 2) * (j + 1) + 1) = (j + 3) * (j + 2) + 2 := by ring
  have e2 : j + 1 + 2 = j + 3 := by ring
  rw [e, e2] at h
  exact h

/-- **R3 gives `k(7,3) ≤ 44` in relative form**: with Tyler's `Bound 6 32` and H2 (no vertex of
degree 8 on 31 vertices), the counting step for `n = 5` closes with a margin of one
(`31 * 12 + 24 = 396 < 397 = 273 + 124`). -/
theorem bound_7_44_of_bigEX (hE : BigEX) : Bound 7 44 := by
  have hE' : ∀ (V : Type) (D : OGraph V), ¬ D.HasTT → ∀ X : Finset V, D.NoIndep X (5 + 1) →
      X.card = 31 → 273 ≤ D.E X X := fun V D hTT X hX hc => hE V D hTT X hX hc
  have h := step_core (n := 5) (m := 31) (L := 273) bound_6_32 hE' (by norm_num)
  simpa using h

theorem bound_7_44_of_ne8 (h : H2_ne8) : Bound 7 44 :=
  bound_7_44_of_bigEX (bigEX_of_H2 (ge9_of_ne8 h))

/-- **`k(n,3) ≤ n² - n + 2` for all `n ≥ 6` (relative form), from R3.** Stated with `n = j + 1`,
`j ≥ 5`: `Bound (j+1) ((j+1) j + 2)`. The base cases are `Bound 6 32` (Tyler) and `Bound 7 44`
(R3); the rest is `step`. -/
theorem bound_quad_of_bound7 (h7 : Bound 7 44) :
    ∀ j, 5 ≤ j → Bound (j + 1) ((j + 1) * j + 2) := by
  have pair : ∀ i, Bound (i + 6) ((i + 6) * (i + 5) + 2) ∧
      Bound (i + 7) ((i + 7) * (i + 6) + 2) := by
    intro i
    induction i with
    | zero => exact ⟨by simpa using bound_6_32, by simpa using h7⟩
    | succ i ih =>
      refine ⟨by simpa [add_assoc] using ih.2, ?_⟩
      have h := step (j := i + 5) (by omega) (by simpa [add_assoc] using ih.1)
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

theorem bound_quad_of_ne8 (h : H2_ne8) : ∀ j, 5 ≤ j → Bound (j + 1) ((j + 1) * j + 2) :=
  bound_quad_of_bound7 (bound_7_44_of_ne8 h)

/-- `Bound n N` gives `k3 n ≤ N` (the whole vertex set of `Fin N` would be a set with no
independent `n`-set and `N` vertices). -/
theorem k3_le_of_bound {n N : ℕ} (h : Bound n N) : k3 n ≤ N := by
  apply Nat.sInf_le
  intro D hD
  have := h (Fin N) D hD.1 Finset.univ (noIndep_univ hD)
  simp at this

/-- **Main theorem: R3 implies `k(n,3) ≤ n(n-1) + 2 = n² - n + 2` for every `n ≥ 6`.**
(R3 is certified by SAT with DRAT proofs in track A2; Lean does not check that part.) -/
theorem k3_le_quad_of_ne8 (h : H2_ne8) (n : ℕ) (hn : 6 ≤ n) : k3 n ≤ n * (n - 1) + 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have := k3_le_of_bound (bound_quad_of_ne8 h j (by omega))
  simpa using this

/-- The same with `k(7,3) ≤ 44` itself as the hypothesis (in relative form): the bound for all
`n ≥ 6` needs nothing beyond Tyler's `k(6,3) ≤ 32` and `k(7,3) ≤ 44`. -/
theorem k3_le_quad_of_bound7 (h7 : Bound 7 44) (n : ℕ) (hn : 6 ≤ n) :
    k3 n ≤ n * (n - 1) + 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  have := k3_le_of_bound (bound_quad_of_bound7 h7 j (by omega))
  simpa using this

end KQuad

end Erdos112
