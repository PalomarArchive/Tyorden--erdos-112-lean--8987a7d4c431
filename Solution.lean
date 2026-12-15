module

public import Erdos112.Quadratic.K63

/-!
# Solution: `k(n,3) ≤ n² - n + 1` for every `n ≥ 6`, from five finite statements

This module imports the proof. It adds no declaration of its own: every declaration of
`Challenge.lean` is already in the imported modules under the same name.

* The definitions `Erdos112.OGraph`, `OGraph.adj`, `OGraph.IsIndep`, `OGraph.HasTT`,
  `OGraph.Free` and `Erdos112.k3` are in `Erdos112/Defs.lean`.
* `Erdos112.K73.degree` and the hypothesis `Erdos112.K73.H2_ne8` are in
  `Erdos112/Quadratic/K73.lean`; the hypotheses `Erdos112.K63.H_ne9`, `K63.H_stage2`,
  `K63.H30_ne7` and `K63.H30_ne8` are in `Erdos112/Quadratic/K63.lean`.
* The theorem `Erdos112.K63.k3_le_quad1'` is proved in `Erdos112/Quadratic/K63.lean`. From the
  five hypotheses and the kernel-checked `k(5,3) ≤ 23` (`Erdos112.bound_5_23`) it derives that
  no `{I_6, L_3}`-free oriented graph on 31 vertices exists (`K63.H31_of`) and that every such
  graph on 30 vertices has minimum degree at least 9 (`K63.H30_ge9_of`). It then applies
  `Erdos112.KQuad1.k3_le_quad1` (`Erdos112/Quadratic/KQuad1.lean`): the base cases
  `k(6,3) ≤ 31` and `k(7,3) ≤ 43` and an induction step for `n ≥ 5`, both by the counting
  argument of `KQuad.step_core` (`Erdos112/Quadratic/KQuad.lean`), which uses Lemma 3(a)
  (`OGraph.count_a`) of `Erdos112/Basic.lean`.

Comparator checks that `Erdos112.K63.k3_le_quad1'` here has the same statement as in
`Challenge.lean`, built on the same definitions, and that its proof uses only the axioms
`propext`, `Quot.sound` and `Classical.choice`. It does not check the five hypotheses; they
are hypotheses of the theorem.
-/
