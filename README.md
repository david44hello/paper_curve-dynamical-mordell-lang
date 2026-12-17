# Pakovich's Conjecture Solved: Two Chaotic Maps Whose Orbits Keep Meeting Share a Common Iterate

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v2` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25317918](https://doi.org/10.5281/zenodo.25317918)

This repository contains the frozen manuscript (`v2`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Pakovich's Conjecture Solved: Two Chaotic Maps Whose Orbits Keep Meeting Share a Common Iterate*.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/curve_dynamical_mordell_lang_v2.pdf` | Frozen `v2` manuscript PDF (21 pages; MD5 `4e5571e8c1695d4f40c02c4456af6de2`) |
| `paper/curve_dynamical_mordell_lang_v2.tex` | Public LaTeX source for `v2` (MD5 `d04e3a90c698724bd129d6bdaf396305`) |
| `paper/fig1_genus_growth.pdf` | Figure 1 vector graphic (MD5 `02c4378ecb9416fd638917b82f0a87fc`) |
| `paper/fig2_euler_gap.pdf` | Figure 2 vector graphic (MD5 `a5a7498d3f5cec66b376de68670d621d`) |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`CurveDML`, `14` mapped declarations + `7` supporting deepening modules, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Scope Summary

| Category | Declarations | Status |
|---|---:|---|
| Unconditional Pure-Mathlib Core Engines | 8 | `PROVED` (Lean's three standard axioms alone) |
| Constructive Consistency Witnesses | 2 | `PROVED` (non-vacuity on concrete dyadic power-map model over `ℤ`) |
| Conditional Main-Theorem Assemblies | 4 | `PROVED GIVEN` explicit typed algebraic-geometry and cited-literature interfaces |

The unconditional core formalizes the paper's self-contained combinatorial, probabilistic, group-theoretic, algebraic, orbifold, height-theoretic, and semigroup engines (Lemma 2.1 genus-to-degree ratio decay, König projective extraction, and Equation (5) reciprocal-cycle bound; Section 3 lazy tree transitions `J_{k,n}`, `2^{-k}` prefix bound, Equation (7), and normal-kernel orbit stabilization `L`; Lemma 4.1 quantitative concentration, monotone bounded integer convergence, Equation (8) four-point bound, Equation (9) postcritical finiteness, and exceptional-set characterization; Sections 5–6 Lemma 5.1 label constancy, Equation (13) exact orbifold Riemann–Hurwitz identity, the universal Hurwitz `-1/42` orbifold Euler characteristic gap, complete parabolic classification, monomial scaling conjugacy, and Laurent-unit signed Chebyshev classification `f = ±T_d`; Section 7 Cauchy–Schwarz fibre-square bound, local ramification inequality, and uniform projection-degree sum bounds; Sections 8–9 canonical height telescoping and Northcott positivity, linear-vs-nonlinear incompatibility, Bézout finite-choice finiteness, periodicity pigeonhole, comparable-degree tuple construction, Equation (17) residual box, translated-subgroup algebra, single-time diagonal reduction, the `(x+1, 2y)` non-example, affine conjugation, and `p`-adic matrix order and convergence radius; Section 10 semigroup invariant-mean, left-reversibility, common-iterate, and centralizer implications plus the `(z^2, z^3)` counterexample). Seven additional pure-Mathlib supporting modules further deepen height-based coordinate comparison, shifted inverse hits, direct set-image periodicity, local-gcd ramification aggregation, bounded-family finiteness, and a `p`-adic analytic Skolem–Mahler–Lech theorem for compact-power operators at any prime.

The four conditional assemblies wire these engines into explicit typed interfaces (`CurveDML/Defs/Core.lean`, zero custom axioms) encapsulating the cited results of Milnor, Moriwaki, Faltings, Ghioca–Tucker–Zieve, Cassels, and Pakovich together with remaining algebraic-geometry and monodromy bridge steps.

See `lean/README.md` for quick verification instructions and `lean/WHAT_TO_READ.md` for a detailed theorem-by-theorem guide and explicit scope boundary.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && lake build CurveDML && lake env lean PrintAxioms.lean)
```

For the sandboxed comparator check (`nanoda 0.4.32`), see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
