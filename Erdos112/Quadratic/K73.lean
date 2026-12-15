-- Provenance: written 2026-11-24 by claude-opus-5-5, research agent A3+L of the research lab run
-- for Tyler Orden. Tyler Orden did not write this file. It imports Tyler's Lean project for
-- 30 <= k(6,3) <= 32 (files Erdos112/*.lean, copied unchanged from the earlier package
-- [folder name redacted]/inputs/lean/erdos112_lean_kernel/) and uses its definitions
-- (Erdos112/Defs.lean) and lemmas (Erdos112/Basic.lean: degsum, count_a, noIndep_nonN, ...).
-- Added to this repository on 15 December 2026 (folder Erdos112/Quadratic/); no text below was changed except module names in import lines and the module-system header (`module`, `public import`, `@[expose] public section`) that the Palomar registry requires.
module

public import Erdos112.Main

@[expose] public section

/-!
# `k(7,3) ≤ 44` from "no vertex of degree 8 on 31 vertices"

This file formalizes the deduction of PROOFS.md F8 (track A2 of the research lab run):

> Let `D` be `{I_7, L_3}`-free on 44 vertices. For each `v`: `d(v) ≤ 12` and
> `|I(v)| ≤ k(6,3) - 1 ≤ 31`, and `d(v) + |I(v)| = 43`, so `d(v) = 12` and `|I(v)| = 31`.
> With `X = I(v)`: the sum over `X` of `d(x)` is `12 * 31 = 372 = e(N⁺(v),X) + e(N⁻(v),X) + 2 e(X)`,
> and `e(N^±(v),X) ≥ 2(31 - 7 + 1) = 50` (Lemma 3(a)), so `2 e(X) ≤ 272`. `X` is `{I_6, L_3}`-free
> on 31 vertices; if every vertex of such a graph has degree at least 9, then `2 e(X) ≥ 279`.

Definitions (oriented graph, independent set, transitive triangle, `{I_n, L_3}`-free, `k3 n`)
are Tyler's, in `Erdos112/Defs.lean`: an `OGraph V` is a relation `arc` on `V` with
`arc x y → ¬ arc y x` (asymmetric, hence irreflexive); `IsIndep T` says no arc joins two members
of `T`; `HasTT` says there are `x, y, z` with `x → y`, `y → z`, `x → z`; `Free n` says no
transitive triangle and no independent set of exactly `n` vertices.

Hypotheses.
* `H1`: no `{I_6, L_3}`-free oriented graph on `Fin 32` (Tyler's `k(6,3) ≤ 32`). In
  `no_free_44_of` it is a hypothesis; in `no_free_44` and `k3_7_le_44` it is discharged by
  Tyler's kernel-checked theorem `Erdos112.upper_bound` (imported, not re-proved here).
* `H2`: every `{I_6, L_3}`-free oriented graph on `Fin 31` has all degrees at least 9
  (`H2_ge9`), or, in the form certified by SAT with DRAT proofs in track A2 (result R3), no vertex
  of degree 8 (`H2_ne8`). The two forms are equivalent given `k(5,3) ≤ 23` (Tyler's kernel-checked
  `bound_5_23`): `ge9_of_ne8`. H2 stays a hypothesis: Lean does not check the SAT certificates.
* The weaker sufficient condition of the last remark of F8 is also proved: at most 6 vertices of
  degree 8 in every such 31-vertex graph (`H2_le6`, theorems `no_free_44_of_le6`,
  `k3_7_le_44_of_le6`; `le6_of_ne8` shows it follows from `H2_ne8`).
-/

namespace Erdos112

open scoped Classical

namespace K73

/-- The degree of `v` in an oriented graph on a finite vertex type: the number of vertices
joined to `v` by an arc in either direction (out-degree plus in-degree). -/
noncomputable def degree {V : Type} [Fintype V] (D : OGraph V) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => D.adj v w)).card

theorem degree_eq {V : Type} [Fintype V] (D : OGraph V) (v : V) :
    degree D v = D.deg Finset.univ v := rfl

/-- The hypothesis H1 (Tyler's `k(6,3) ≤ 32`): there is no `{I_6, L_3}`-free oriented graph on
32 vertices. -/
def H1 : Prop := ∀ D : OGraph (Fin 32), ¬ D.Free 6

/-- The hypothesis H2 in the form of the brief: in every `{I_6, L_3}`-free oriented graph on 31
vertices every vertex has degree at least 9. -/
def H2_ge9 : Prop := ∀ D : OGraph (Fin 31), D.Free 6 → ∀ v, 9 ≤ degree D v

/-- The hypothesis H2 in the form certified in track A2 (result R3): no `{I_6, L_3}`-free
oriented graph on 31 vertices has a vertex of degree 8. -/
def H2_ne8 : Prop := ∀ D : OGraph (Fin 31), D.Free 6 → ∀ v, degree D v ≠ 8

/-- The oriented graph induced on `W` by a map `f : W → V` (arcs pulled back along `f`). -/
def comap {V W : Type} (D : OGraph V) (f : W → V) : OGraph W :=
  ⟨fun x y => D.arc (f x) (f y), fun x y h => D.asymm (f x) (f y) h⟩

/-- Pulling back along an injective map into a vertex set `X` with no transitive triangle and
no independent `n`-set gives an `{I_n, L_3}`-free oriented graph. -/
theorem comap_free {V W : Type} (D : OGraph V) (hTT : ¬ D.HasTT) {X : Finset V} {n : ℕ}
    (hX : D.NoIndep X n) (f : W → V) (hf : Function.Injective f) (hfX : ∀ w, f w ∈ X) :
    (comap D f).Free n := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, z, h1, h2, h3⟩
    exact hTT ⟨f x, f y, f z, h1, h2, h3⟩
  · intro T hT hc
    have hI : D.IsIndep (T.map ⟨f, hf⟩) := by
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hb
      exact hT x hx y hy hab
    have hsub : T.map ⟨f, hf⟩ ⊆ X := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.1 ha
      exact hfX x
    have h := hX _ hsub hI
    rw [Finset.card_map] at h
    omega

/-- Degrees are preserved when a vertex set `X` is relabelled by `Fin m`. -/
theorem degree_comap {V : Type} (D : OGraph V) (X : Finset V) {m : ℕ} (e : Fin m ≃ X)
    (i : Fin m) : degree (comap D (fun j => (e j).1)) i = D.deg X (e i).1 := by
  unfold degree
  rw [D.deg_eq_sum X, Finset.card_filter, ← Finset.sum_coe_sort X]
  exact Fintype.sum_equiv e _ _ (fun j => rfl)

/-- An `{I_n, L_3}`-free graph has no independent set of `n` or more vertices. -/
theorem noIndep_univ {V : Type} [Fintype V] {D : OGraph V} {n : ℕ} (hD : D.Free n) :
    D.NoIndep Finset.univ n := by
  intro T _ hT
  by_contra hc
  obtain ⟨T', hT', hc'⟩ := Finset.exists_subset_card_eq (show n ≤ T.card by omega)
  exact hD.2 T' (D.isIndep_mono hT hT') hc'

/-- H1 on `Fin 32` gives Tyler's relative form `Bound 6 32` (every vertex set with no
transitive triangle and no independent 6-set, in any oriented graph, has at most 31 vertices). -/
theorem bound_6_32_of_H1 (h1 : H1) : Bound 6 32 := by
  apply bound_of_exact
  intro V D hTT S hS hc
  have e : Fin 32 ≃ S := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  exact h1 (comap D (fun j => (e j).1))
    (comap_free D hTT hS _ (fun a b h => e.injective (Subtype.ext h)) (fun j => (e j).2))

/-- H2 transported to a 31-vertex set `X` inside any oriented graph. -/
theorem deg_ge_of_H2 (h2 : H2_ge9) {V : Type} (D : OGraph V) (hTT : ¬ D.HasTT)
    {X : Finset V} (hX : D.NoIndep X 6) (hc : X.card = 31) : ∀ x ∈ X, 9 ≤ D.deg X x := by
  intro x hx
  have e : Fin 31 ≃ X := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  have h := h2 (comap D (fun j => (e j).1))
    (comap_free D hTT hX _ (fun a b h => e.injective (Subtype.ext h)) (fun j => (e j).2))
    (e.symm ⟨x, hx⟩)
  rw [degree_comap] at h
  simpa using h

/-- `hE` says: in any oriented graph with no transitive triangle, a 31-vertex set `X` with no
independent 6-set has degree sum `∑_{x ∈ X} d_X(x) = 2 e(X)` at least 273. -/
def BigEX : Prop := ∀ (V : Type) (D : OGraph V), ¬ D.HasTT → ∀ X : Finset V, D.NoIndep X 6 →
  X.card = 31 → 273 ≤ D.E X X

/-- **The core of PROOFS.md F8.** If `Bound 6 32` (H1 in relative form) holds and every
31-vertex set as above has `2 e(X) ≥ 273`, then no `{I_7, L_3}`-free oriented graph on 44
vertices exists (the count gives `2 e(X) ≤ 372 - 50 - 50 = 272`). -/
theorem no_free_44_core (hB : Bound 6 32) (hE : BigEX) (D : OGraph (Fin 44)) :
    ¬ D.Free 7 := by
  intro hD
  have hTT := hD.1
  have hS : D.NoIndep Finset.univ 7 := noIndep_univ hD
  -- every vertex has 6 out-neighbours, 6 in-neighbours and 31 non-neighbours
  have key : ∀ v, (D.outN Finset.univ v).card = 6 ∧ (D.inN Finset.univ v).card = 6 ∧
      (D.nonN Finset.univ v).card = 31 := by
    intro v
    have h1 := D.card_split (Finset.mem_univ v)
    have h2 := D.card_outN_lt hTT hS v
    have h3 := D.card_inN_lt hTT hS v
    have h4 := hB _ D hTT _ (D.noIndep_nonN (Finset.mem_univ v) hS)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hdeg : ∀ x, D.deg Finset.univ x = 12 := by
    intro x
    rw [D.deg_eq]
    have := key x
    omega
  have v : Fin 44 := 0
  obtain ⟨hout, hin, hX⟩ := key v
  -- degree sum over X = I(v): 12 * 31 = e(N⁺,X) + e(N⁻,X) + 2 e(X)
  have hsum := D.degsum (Finset.mem_univ v)
  have hL : ∑ c ∈ D.nonN Finset.univ v, D.deg Finset.univ c = 31 * 12 := by
    rw [Finset.sum_congr rfl (fun c _ => hdeg c), Finset.sum_const, hX, smul_eq_mul]
  -- Lemma 3(a): e(N^±(v), X) ≥ 2 (31 - 6) = 50
  have hEo := D.count_a hTT hS (D.outN_subset _ v) (D.nonN_subset _ v) (D.indep_outN hTT _ v)
    (D.disjoint_outN_nonN _ v) (by omega)
  have hEi := D.count_a hTT hS (D.inN_subset _ v) (D.nonN_subset _ v) (D.indep_inN hTT _ v)
    (D.disjoint_inN_nonN _ v) (by omega)
  -- the hypothesis on X = I(v): 2 e(X) ≥ 273
  have hXX := hE _ D hTT _ (D.noIndep_nonN (Finset.mem_univ v) hS) hX
  omega

/-- H2 (minimum degree at least 9) gives `2 e(X) ≥ 279 ≥ 273`. -/
theorem bigEX_of_H2 (h2 : H2_ge9) : BigEX := by
  intro V D hTT X hX hc
  have h := le_sum_of_le (s := X) (f := fun x => D.deg X x) (n := 9) (deg_ge_of_H2 h2 D hTT hX hc)
  rw [hc] at h
  have : 31 * 9 ≤ D.E X X := h
  omega

/-- **The deduction of PROOFS.md F8, with both hypotheses explicit.** If no
`{I_6, L_3}`-free oriented graph on 32 vertices exists (relative form `Bound 6 32`), and every
`{I_6, L_3}`-free oriented graph on 31 vertices has minimum degree at least 9, then no
`{I_7, L_3}`-free oriented graph on 44 vertices exists. -/
theorem no_free_44_of_bound (hB : Bound 6 32) (h2 : H2_ge9) (D : OGraph (Fin 44)) :
    ¬ D.Free 7 :=
  no_free_44_core hB (bigEX_of_H2 h2) D

/-- **F8 with H1 and H2 as hypotheses**, in the form of the brief. -/
theorem no_free_44_of (h1 : H1) (h2 : H2_ge9) (D : OGraph (Fin 44)) : ¬ D.Free 7 :=
  no_free_44_of_bound (bound_6_32_of_H1 h1) h2 D

/-- H1 holds: it is Tyler's kernel-checked theorem `Erdos112.upper_bound` (`k(6,3) ≤ 32`). -/
theorem h1_holds : H1 := fun D => upper_bound (by simp) D

/-- **F8 with H1 discharged by Tyler's kernel-checked proof of `k(6,3) ≤ 32`**: if every
`{I_6, L_3}`-free oriented graph on 31 vertices has minimum degree at least 9, then no
`{I_7, L_3}`-free oriented graph on 44 vertices exists. -/
theorem no_free_44 (h2 : H2_ge9) (D : OGraph (Fin 44)) : ¬ D.Free 7 :=
  no_free_44_of_bound bound_6_32 h2 D

/-- In a `{I_6, L_3}`-free oriented graph on 31 vertices every degree is at least 8
(PROOFS.md F0 with `k(5,3) ≤ 23`, Tyler's kernel-checked `bound_5_23`). -/
theorem degree_ge8 (D : OGraph (Fin 31)) (hD : D.Free 6) (v : Fin 31) : 8 ≤ degree D v := by
  have hS : D.NoIndep Finset.univ 6 := noIndep_univ hD
  have h1 := D.card_split (Finset.mem_univ v)
  have h4 := bound_5_23 _ D hD.1 _ (D.noIndep_nonN (Finset.mem_univ v) hS)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [degree_eq, D.deg_eq]
  omega

/-- The certified form of H2 (no vertex of degree 8, track A2 result R3) implies the form
used above (minimum degree at least 9). -/
theorem ge9_of_ne8 (h : H2_ne8) : H2_ge9 := by
  intro D hD v
  have := degree_ge8 D hD v
  have := h D hD v
  omega

/-- **`k(7,3) ≤ 44` from result R3 of track A2**: if no `{I_6, L_3}`-free oriented graph on 31
vertices has a vertex of degree 8, then no `{I_7, L_3}`-free oriented graph on 44 vertices
exists. H1 is discharged by Tyler's kernel-checked proof. -/
theorem no_free_44_of_ne8 (h : H2_ne8) (D : OGraph (Fin 44)) : ¬ D.Free 7 :=
  no_free_44 (ge9_of_ne8 h) D

/-- The same conclusion for Tyler's number `k3 7` (`Erdos112/Defs.lean`): `k(7,3) ≤ 44`. -/
theorem k3_7_le_44 (h : H2_ne8) : k3 7 ≤ 44 :=
  Nat.sInf_le (fun D => no_free_44_of_ne8 h D)

/-! ## The weaker sufficient condition of PROOFS.md F8 (last remark)

It is enough that every `{I_6, L_3}`-free oriented graph on 31 vertices has at most 6 vertices
of degree 8: all degrees are at least 8 (`degree_ge8`), so the degree sum is at least
`9 * 31 - 6 = 273 > 272`. -/

/-- The weaker hypothesis: at most 6 vertices of degree 8. -/
def H2_le6 : Prop := ∀ D : OGraph (Fin 31), D.Free 6 →
  (Finset.univ.filter (fun v => degree D v = 8)).card ≤ 6

theorem le6_of_ne8 (h : H2_ne8) : H2_le6 := by
  intro D hD
  have h0 : Finset.univ.filter (fun v => degree D v = 8) = ∅ :=
    Finset.filter_false_of_mem (fun v _ => h D hD v)
  rw [h0, Finset.card_empty]
  omega

/-- Under `H2_le6`, a `{I_6, L_3}`-free oriented graph on 31 vertices has degree sum at least
273. -/
theorem degsum_ge (h : H2_le6) (D : OGraph (Fin 31)) (hD : D.Free 6) :
    273 ≤ ∑ v, degree D v := by
  have h6 := h D hD
  have key : ∀ v ∈ (Finset.univ : Finset (Fin 31)),
      9 ≤ degree D v + (if degree D v = 8 then 1 else 0) := by
    intro v _
    have := degree_ge8 D hD v
    split_ifs with hv <;> omega
  have hs := le_sum_of_le key
  rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.card_univ, Fintype.card_fin] at hs
  omega

/-- `H2_le6` transported to a 31-vertex set `X` inside any oriented graph. -/
theorem bigEX_of_le6 (h : H2_le6) : BigEX := by
  intro V D hTT X hX hc
  have e : Fin 31 ≃ X := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  have h1 := degsum_ge h (comap D (fun j => (e j).1))
    (comap_free D hTT hX _ (fun a b h => e.injective (Subtype.ext h)) (fun j => (e j).2))
  have h2 : ∑ i, degree (comap D (fun j => (e j).1)) i = D.E X X := by
    unfold OGraph.E
    rw [← Finset.sum_coe_sort X]
    exact Fintype.sum_equiv e _ _ (fun i => degree_comap D X e i)
  omega

/-- **`k(7,3) ≤ 44` from the weaker condition**: if every `{I_6, L_3}`-free oriented graph on 31
vertices has at most 6 vertices of degree 8, then no `{I_7, L_3}`-free oriented graph on 44
vertices exists. H1 is discharged by Tyler's kernel-checked proof. -/
theorem no_free_44_of_le6 (h : H2_le6) (D : OGraph (Fin 44)) : ¬ D.Free 7 :=
  no_free_44_core bound_6_32 (bigEX_of_le6 h) D

theorem k3_7_le_44_of_le6 (h : H2_le6) : k3 7 ≤ 44 :=
  Nat.sInf_le (fun D => no_free_44_of_le6 h D)

end K73

end Erdos112
