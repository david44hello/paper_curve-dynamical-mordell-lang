# Pakovich's Conjecture Solved: Two Chaotic Maps Whose Orbits Keep Meeting Share a Common Iterate

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/PKGSC.KPVKF  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25583028  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25317918  
**Hexagon:** https://hexagonmath.org/2612.03303  

This repository contains the frozen manuscript (`v3`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Pakovich's Conjecture Solved: Two Chaotic Maps Whose Orbits Keep Meeting Share a Common Iterate*.

## Repository Contents

- `paper/curve_dynamical_mordell_lang_v3.pdf` — Frozen `v3` manuscript PDF (21 pages).
- `paper/curve_dynamical_mordell_lang_v3.tex` — Public LaTeX source for `v3` (with `paper/fig1_genus_growth.pdf` and `paper/fig2_euler_gap.pdf`).
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 formalization (`CurveDML`) and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_curve-dynamical-mordell-lang/tree/v2/lean), Apache License 2.0).
- Earlier release: tag [`v2`](https://github.com/david44hello/paper_curve-dynamical-mordell-lang/tree/v2).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_curve-dynamical-mordell-lang/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 10 of 14 checked statements are proved unconditionally (eight core combinatorial, monodromy-tower, orbifold, polynomial, fibre-degree, canonical-height, p-adic interpolation, and semigroup engines across Sections 2–10 and Lemmas 2.1, 4.1, and 5.1 (covering genus-to-degree decay, the reciprocal-cycle and tree-transition bounds, postcritical finiteness, the Hurwitz -1/42 orbifold Euler-characteristic gap, monomial and signed Chebyshev classification, fibre-square degree sums, height telescoping, the residual box, and semigroup implications) together with two constructive non-vacuity witnesses for the typed interfaces), and 4 (the main assemblies for Theorems D, B, A (for reduced irreducible dominant curves with infinite coordinate orbits), and C) are proved from four explicit typed interfaces encoding cited results of Milnor (Milnor, 2006), Moriwaki (Moriwaki, 2000), Faltings (Faltings, 1986), Ghioca–Tucker–Zieve (Ghioca, Tucker, and Zieve, 2011), Cassels (Cassels, 1976), and Pakovich (Pakovich, 2022, 2023) together with unformalized algebraic-geometry, inverse-fibre-product, and monodromy steps of this paper, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The unconditional geometric statements of Theorems A–D (including the projection-degree symmetry remark in Theorem D), the realization of the four typed interfaces for complex rational maps on the projective line, and the algebraic-geometry and monodromy bridges are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 22:40:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981359** (`2026-12-23 23:27:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
