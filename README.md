# Erdős Problem #112: a machine-checked proof that 30 ≤ k(6,3) ≤ 32

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24237180.svg)](https://doi.org/10.5281/zenodo.24237180)

**The first Lean proof on Erdős Problem #112.** This repository contains a complete Lean 4 proof of new bounds on the Erdős-Rado number k(6,3), which is defined below. Lean's kernel, the small trusted program that checks every proof step, checks the whole proof. The proof uses no `sorry` (Lean's placeholder for a missing proof), no `native_decide` (a shortcut that trusts compiled code), and no axioms beyond Lean's three standard ones.

```lean
theorem Erdos112.k63_bounds : 30 ≤ k3 6 ∧ k3 6 ≤ 32
```

Before this work, the best known bounds were 29 ≤ k(6,3) ≤ 33. The lower bound 29 is due to Daniel Kirtchakov ([Zenodo, 11 August 2026](https://doi.org/10.5281/zenodo.21890619)), from a 28-vertex circulant oriented graph, which our search found independently on 7 November 2026 (his record is earlier); the upper bound 33 is due to Ihringer, Rajendraprasad and Weinert (2021). Every known value of k(n,3) (n = 3, 4, 5) fit the formula n² − n + 3, which predicts 33 for n = 6. The proof shows that the formula fails at n = 6. It narrows k(6,3) to three possible values: 30, 31 and 32.

- **Author:** Tyler Satchel Orden, independent researcher, ORCID [0009-0004-9205-7422](https://orcid.org/0009-0004-9205-7422)
- **Date of this proof:** 14 November 2026. Version 1.0 (17:22 PST) proved the bounds with two compiled search runs. Version 1.1 (the same evening) removed them, so Lean's kernel now checks the whole proof. Both versions are archived at Zenodo: all versions https://doi.org/10.5281/zenodo.24237180 (v1.0 10.5281/zenodo.24237181; v1.1 10.5281/zenodo.24241452)
- **Paper:** T. S. Orden, *New bounds on the Erdős-Rado number k(6,3)*, preprint [aiXiv:2611.02312](https://aixiv.online/abs/2611.02312) (November 2026). Data and code: https://doi.org/10.5281/zenodo.24064871
- **Problem page:** [Erdős Problem #112](https://www.erdosproblems.com/112); community database entry in [teorth/erdosproblems](https://github.com/teorth/erdosproblems)

## The problem

Erdős and Rado asked for the number k(n,m). It is the least k such that every directed graph on k vertices contains one of two things: n vertices with no arc between any two of them, or a transitive tournament on m vertices. A transitive tournament is a set of vertices that can be put in an order so that each vertex has an arc to every later one. Vertices with no arc between any two of them are called independent, and a transitive tournament on 3 vertices is called a transitive triangle. For m = 3 the exact values were known only up to n = 5: k(3,3) = 9, k(4,3) = 15, k(5,3) = 23 (Bermond; Ihringer, Rajendraprasad and Weinert, 2021).

## What is proved

| | Statement | How it is checked |
|---|---|---|
| Lower bound | an oriented graph (a directed graph with at most one arc between any two vertices) on 29 vertices with no transitive triangle and no 6 independent vertices, so k(6,3) ≥ 30 | entirely by Lean's kernel (`decide +kernel`), only Lean's three standard axioms |
| Upper bound | every oriented graph on 32 or more vertices has a transitive triangle or 6 independent vertices, so k(6,3) ≤ 32 | entirely by Lean's kernel, including the exhaustive case analysis of Lemma 8 (49 kernel computations, none over about 10 seconds) |
| Earlier values | k(3,3) ≤ 9, k(4,3) ≤ 15, k(5,3) ≤ 23 | re-proved in Lean, not cited |

`#print axioms Erdos112.k63_bounds` lists only `propext`, `Classical.choice` and `Quot.sound`, the axioms that every proof in Mathlib (Lean's mathematics library) uses. The proof trusts nothing beyond the Lean kernel: no compiled code, no external solver, no citation of earlier results. The definition of k(n,3) in `Erdos112/Defs.lean` (47 lines) is word for word the paper's: the least k such that every oriented graph on k vertices has n independent vertices or a transitive triangle. The 29-vertex graph in `Erdos112/Lower.lean` is identical to the deposited file `docs/witness_n29_m6_anneal.txt` (SHA-256 `5c1cc09c6df4a0b6dba4c3171c2eb620c89993b33a097da428ebbd176cacb3fa`).

## Earlier work and priority

Daniel Kirtchakov's Zenodo record of 11 August 2026 ([10.5281/zenodo.21890619](https://doi.org/10.5281/zenodo.21890619)) proves 29 ≤ k(6,3) with the circulant oriented graph Cay(Z_28, {3,8,10,12,17}), and determines k(3,4) = 21 with SAT proofs whose LRAT certificates are replayed by an independent checker. That is an earlier machine-checked result on Erdős Problem #112 than this one. The 28-vertex circulant Cay(Z_28, {1,4,12,15,22}) that this project's own search found is his graph relabelled by x → 5x (mod 28). The 29-vertex graph proved here is a different graph, and the upper bound 32 is new.

As of 15 November 2026, the community database of Erdős problems lists #112 with no formalized solution (`formal_status: unformalized`, data/problems.yaml). The public Lean files on #112 state the problem without proving any bound: an open pull request to google-deepmind/formal-conjectures (September 2026) and others. To the author's knowledge this is the first Lean proof of any result on the problem. The bounds narrow k(6,3) to {30, 31, 32}; they do not determine k(n,m), so #112 remains open.

## Check it yourself (about 2 minutes)

You need [elan](https://github.com/leanprover/elan) (the Lean version manager) and about 8 GB of disk space for the compiled Mathlib.

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

`lake build` checks every proof (about 1.5 minutes on a laptop once the Mathlib cache is downloaded). `Axioms.lean` prints the axioms each main theorem depends on. `grep -rn sorry Erdos112` prints nothing. Versions: Lean 4.35.0, Mathlib v4.35.0 (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`), pinned in `lake-manifest.json`.

## Files

- `Erdos112/Defs.lean`: oriented graphs, independent sets, transitive triangles, k(n,3)
- `Erdos112/Basic.lean`, `Erdos112/Upper.lean`, `Erdos112/LemmaB.lean`: the upper-bound argument
- `Erdos112/Lower.lean`: the 29-vertex graph and its check
- `Erdos112/KSearch.lean`, `Erdos112/KData.lean`, `Erdos112/KCover.lean`, `Erdos112/KCheck/`, `Erdos112/KSound.lean`: the kernel-checked case analysis of Lemma 8 and its soundness proof (`tools/` holds the untrusted generator of the data tables; the kernel rejects the proof if the data is wrong)
- `Erdos112Search.lean`, `Erdos112/SearchSound.lean`, `LemmaBMain.lean`: the earlier native search of v1.0, kept as an optional cross-check, not used by the proof
- `Erdos112/Main.lean`: the final theorems
- `docs/KERNEL_PROOF_NOTES.md`: how the kernel-only proof of Lemma 8 works (v1.1)
- `docs/TECHNICAL_NOTES.md`: file-by-file map to the paper and where the Lean route differs from the paper (written for v1.0, which used `native_decide` for Lemma 8)
- `docs/STATEMENT_AUDIT_2026-11-14.md`: a separate review that the Lean statement means what the paper says (made on v1.0; the definitions and theorem statements are unchanged in v1.1)
- `Erdos112/Quadratic/`, `Erdos112Quadratic.lean`, `AxiomsQuadratic.lean`: a conditional deduction added 15 December 2026; see the section "Conditional bound" below

## Conditional bound: k(n,3) ≤ n² - n + 1 for n ≥ 6, from five finite statements that Lean does not check

Date: 15 December 2026. This section is about the files `Erdos112/Quadratic/` (modules `K73`, `KQuad`, `KQuad1`, `K63`), `Erdos112Quadratic.lean` and `AxiomsQuadratic.lean`, added on that date. They use the proof of 30 ≤ k(6,3) ≤ 32 above and do not change it.

**What Lean checks.** Lean checks a deduction: k(n,3) ≤ n² - n + 1 for every n ≥ 6 follows from five finite statements that Lean does not check. In these statements a graph is an oriented graph with no transitive triangle and no 6 independent vertices, and the degree of a vertex is the number of vertices joined to it by an arc in either direction.

1. `H2_ne8`: no such graph on 31 vertices has a vertex of degree 8.
2. `H_ne9`: no such graph on 31 vertices has a vertex of degree 9.
3. `H_stage2`: every such graph on 31 vertices has a vertex of degree at most 9.
4. `H30_ne7`: no such graph on 30 vertices has a vertex of degree 7.
5. `H30_ne8`: no such graph on 30 vertices has a vertex of degree 8.

The main theorem takes the five statements as explicit hypotheses:

```lean
theorem Erdos112.K63.k3_le_quad1' (h8 : H2_ne8) (h9 : H_ne9) (hs : H_stage2)
    (h7' : H30_ne7) (h8' : H30_ne8) (n : ℕ) (hn : 6 ≤ n) : k3 n ≤ n * (n - 1) + 1
```

From the same statements the files also prove k(7,3) ≤ 43 (`K63.k3_7_le_43'`) and, from the first three alone, k(6,3) ≤ 31 (`K63.k3_6_le_31`). From the first statement alone they prove k(n,3) ≤ n² - n + 2 for every n ≥ 6 (`KQuad.k3_le_quad_of_ne8`) and k(7,3) ≤ 44 (`K73.k3_7_le_44`). The proofs use the kernel-checked bounds k(5,3) ≤ 23 and k(6,3) ≤ 32 of this repository and its definitions in `Erdos112/Defs.lean`; the degree is defined in `Erdos112/Quadratic/K73.lean`. Taken together, the three statements on 31 vertices say that no such graph on 31 vertices exists. The two statements on 30 vertices say something only if such a graph on 30 vertices exists, and that is open. `lake env lean AxiomsQuadratic.lean` prints, for each of the five theorems named here, only the axioms `propext`, `Classical.choice` and `Quot.sound`.

**What Lean does not check.** Lean does not check any of the five statements. They come from computer searches: hand arguments reduce them to lists of small graphs and to SAT instances, and a SAT solver reports every instance unsatisfiable. The solver's proofs were checked by a proof checker written in the same computation, and no outside checker has been run on them. Part of the work, including statements 1 and 4, was repeated on a second computer with programs written separately. The searches, what was checked and by what means, and what was still running on 15 December 2026 are described in Section 4 of the note T. S. Orden, *The oriented Ramsey numbers k(n,3) are at most n² - n + 1 for n ≥ 6* (15 December 2026), https://doi.org/10.5281/zenodo.25228578. Section 3 of the note gives the deduction by hand and Section 5 describes this Lean check. The Zenodo record also holds the code and the records of the searches. Some of the five statements were announced by others on 1 and 3 December 2026, as were k(6,3) ≤ 31 and the bound n² - n + 2; the note gives the references.

**Registry files.** On this branch, `Challenge.lean` (it imports only Mathlib) states the theorem with its five hypotheses and `sorry` in place of the proof; `Solution.lean` imports the proof; `comparator-quadratic.json` names the one compared theorem, `Erdos112.K63.k3_le_quad1'`, and the three permitted axioms; `formalization.yaml` is the project record. Without `bwrap`, `lake env lean --run tools/CompareStatements.lean Erdos112.K63.k3_le_quad1'` prints `RESULT: PASS` when the two files state the same theorem on the same definitions and the proof uses only those axioms. On this branch every Lean file uses Lean's module system (`module`, `public import`, `@[expose] public section`); no definition, statement or proof was changed.

**Status.** The theorem is computer-assisted and has not been peer reviewed. It is proved in Lean only from five finite statements that Lean does not check, so it is not a Lean proof of the bound by itself. The four Lean files were written by an AI agent (Claude) for the author, as the comment at the top of each file says.

Claude (Anthropic), a large language model, assisted this work under my direction: it wrote and checked the Lean code, ran the builds and reviewed the formal statement against the paper; the text is my own and I take full responsibility for it.

## How to cite

> Tyler Satchel Orden, *Erdős Problem #112: a machine-checked proof that 30 ≤ k(6,3) ≤ 32* (Lean 4), version 1.1, Zenodo, 2026. https://doi.org/10.5281/zenodo.24241452

Please also cite the paper (Zenodo record above). A `CITATION.cff` file is included; GitHub shows a "Cite this repository" button.

## Use of AI

Claude (Anthropic), a large language model, assisted this work under my direction: it wrote and checked the Lean code, ran the builds and reviewed the formal statement against the paper; the text is my own and I take full responsibility for it.

## License

MIT (see `LICENSE`).
