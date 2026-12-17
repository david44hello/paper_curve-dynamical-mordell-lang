# What to Read (`CurveDML`)

This guide explains what is proved unconditionally in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), what enters as explicit typed hypotheses in `CurveDML/Defs/Core.lean`, and how the formalization aligns with *Dynamical Mordell–Lang for curves in products of independent rational orbits and the common iterate conjecture*.

## 1. File Map

- `CurveDML/Defs/Core.lean` – Shared mathematical definitions (`ProjectiveSystem`, `TreeSheet`, `treeJ`, `MonodromyTower`, `OrbWeight`, `orbEuler`, `IsParabolicFiniteSignature`, `IsComparableTuple`, `BasicHitSet`, `IsFiniteUnionBasicHitSets`, `ArithProg`, `IsFiniteUnionArithProgAndFinite`, `MapSemigroup`, `FinitelyAdditiveProb`, `IsLeftInvariantMean`, `IsTwoSidedInvariantMean`, `IsLeftReversible`, `HasCommonIterate`, `InCentralizerUnion`) and the explicit typed interfaces (`RationalMapSpace`, `TheoremDInterface`, `TheoremBInterface`, `TheoremAInterface`, `TheoremCInterface`).
- `CurveDML/Paper/Statements.lean` – The 14 top-level declarations checked by `PrintAxioms.lean` and compared against `comparator/Challenge.lean`.
- `CurveDML/Proofs/` – Ten primary proof modules discharging the 14 declarations:
  - `PersistentFamily.lean` (Section 2: Lemma 2.1 ratio decay, König projective extraction, Equation (5)),
  - `TreeTransitions.lean` (Section 3: doubly-stochastic `J_{k,n}`, `2^{-k}` prefix bound, Equation (7), group invariance, normal-kernel orbit stabilization `L`),
  - `DeterminismAndPostcritical.lean` (Section 4: Lemma 4.1 quantitative concentration, monotone bounded limit constancy, Equation (8) four-point bound, Equation (9) postcritical finiteness, exceptional sets),
  - `OrbifoldEulerGap.lean` (Sections 5–6: component size `≥ 2^n`, Lemma 5.1 edge constancy, Equation (13) exact orbifold Riemann–Hurwitz identity, universal Hurwitz `-1/42` gap, parabolic classification, block contradiction),
  - `SpecialClassification.lean` (Section 6: `χ = 0` forcing, monomial scaling conjugacy for `c z^{±d}`, even-multiplicity square factorization `f^2 - 1 = (X^2 - 1) g^2`, Laurent-unit Chebyshev classification `f = ±T_d`),
  - `FibreSquareBound.lean` (Section 7: Cauchy–Schwarz equal-image lower bound, `j - gcd(i, j) ≤ i(j - 1)`, uniform projection-degree sum bounds `b ≤ 2 q d^k` and `a ≤ 2 p c d^k`),
  - `HeightsAndDML.lean` (Sections 8–9: canonical height telescoping and Northcott positivity, linear-vs-nonlinear incompatibility, Bézout finite-choice finiteness, comparable-degree divergence and periodicity pigeonhole, comparable-degree tuple construction, Equation (17) residual box, 1D orbit hit structure, diagonal reduction, product closure, `(x+1, 2y)` non-example, affine conjugation, finite `GL_m(R)` order, and `p`-adic radius `p^{-1} < p^{-1/(p-1)}`),
  - `SemigroupReversibility.lean` (Section 10: semigroup implications `(1)→(2)→(3)`, `(4)→(3)`, `(4)→(5)`, common-iterate transitivity, `(z^2, z^3)` counterexample),
  - `ConsistencyWitnesses.lean` (constructive individual and joint non-vacuity of all typed interfaces on an explicit dyadic power-map model over `ℤ` with a Følner/ultrafilter two-sided invariant mean),
  - `MainAssemblies.lean` (end-to-end conditional assemblies of Theorems D, B, A, and C).
- Supporting pure-Mathlib deepening modules (compiled as part of `CurveDML`):
  - `HeightComparison.lean` (derives `IsComparableTuple` on all hits and eliminates the coordinate-boundedness interface field directly from `moriwaki_height`),
  - `ShiftedHits.lean` and `InversePeriod.lean` (derives wandering-orbit injectivity, shifted inverse-hit infinitude, low-genus component extraction, and set-image periodicity/common iterates directly on point sets),
  - `FibreRamification.lean` and `BoundedFamilies.lean` (derives aggregate local-gcd ramification bounds and set-family finiteness from Northcott and Bézout separation),
  - `AnalyticTimes.lean` and `CompactPowers.lean` (proves a `p`-adic analytic Skolem–Mahler–Lech theorem `arithmetic_of_compact_powers` for compact-power Banach-algebra units at any prime `p`).

## 2. Explicit Scope and Cited External Sources

Zero custom `axiom` declarations appear anywhere in the repository; every theorem depends solely on subsets of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

The 4 conditional main-theorem assemblies take explicit typed interfaces encapsulating the following cited results and algebraic-geometry/monodromy bridge primitives not yet in Mathlib:

1. **Milnor `[Mi]`** (J. Milnor, *On Lattès maps*, in *Dynamics on the Riemann Sphere*, EMS, 2006, Theorem 4.1, equation (7)) – parabolic orbifold classification of Lattès maps in `TheoremDInterface.persistent_dichotomy`.
2. **Moriwaki `[Mo]`** (A. Moriwaki, *Arithmetic height functions over finitely generated fields*, Invent. Math. 140 (2000), 101–142, §§3–4, Prop. 1.3(2), Cor. 3.3.5, Prop. 3.3.7, Thm. 4.3) – height function with Equation (16) functoriality and Northcott finiteness over finitely generated fields in `TheoremAInterface.moriwaki_height` and `TheoremBInterface.bezout_test_points`.
3. **Faltings `[Fa]`** (G. Faltings, *Complements to Mordell*, in *Rational Points*, Vieweg, 1986, Chapter VI, Theorem 3, p. 205) – genus bound `g ≤ 1` for curves with infinitely many points over a finitely generated field of characteristic zero in `TheoremAInterface.faltings_low_genus`.
4. **Ghioca–Tucker–Zieve `[GTZ11]`** (D. Ghioca, T. J. Tucker, and M. E. Zieve, *The Mordell–Lang question for endomorphisms of semiabelian varieties*, J. Théor. Nombres Bordeaux 23 (2011), 645–666, Theorem 1.3(a)) – diagonalizable semiabelian independent-time case in `TheoremAInterface.special_factors_dml`.
5. **Cassels `[Ca]`** (J. W. S. Cassels, *An embedding theorem for fields*, Bull. Austral. Math. Soc. 14 (1976), 193–198) – embedding of finitely generated fields into finite extensions of `ℚ_p` for the all-linear single-time case in `TheoremAInterface.all_linear_single_time` (the `p`-adic analytic interpolation step is proved unconditionally in `CompactPowers.lean`).
6. **Pakovich `[P23]`** (F. Pakovich, *Tame rational functions: Decompositions of iterates and orbit intersections*, J. Eur. Math. Soc. 25 (2023), 3953–3978, Theorem 1.6) – common iterate for two special maps with infinite orbit intersection in `TheoremCInterface.pakovich_P23_thm_1_6`.
7. **Pakovich `[P22]`** (F. Pakovich, *On amenable semigroups of rational functions*, Trans. Amer. Math. Soc. 375 (2022), 7945–7979, Theorems 2.15 and 2.19) – centralizer characterization and two-sided invariant mean in `TheoremCInterface.pakovich_P22_thms_2_15_2_19`.

### Scope Notes and Route Differences

- **Theorem D projection-degree symmetry:** Theorem D in the paper remarks that both projections of a self-fibre-product component have the same degree; `thm_D_uniform_self_fibre_product_genus_growth` formalizes the main uniform genus-growth conclusion `(2g(C) - 2) / a(C) → +∞`.
- **Theorem A reduction scope:** `thm_A_independent_time_and_single_time_dml` formalizes the reduced irreducible dominant curve and infinite-coordinate-orbit core (`r ≥ 2`, `dominatesAll C`, infinite coordinate orbits), while the Section 9 reduction lemmas (single-coordinate orbit hits, product closure of translated subgroup sets, diagonal intersection, and the `(x+1, 2y)` non-example) are proved unconditionally in `HeightsAndDML.lean`.
- **Section 6 Chebyshev proof route:** `SpecialClassification.lean` proves the signed Chebyshev classification `f = ±T_d` purely algebraically inside the complex Laurent polynomial ring `ℂ[T;T⁻¹]` (classifying units via shifting to `ℂ[X]` and `p * q = X^K`), matching the paper's `x = (z + z⁻¹)/2` substitution without analytic poles.
- **Section 9.3 `p`-adic analytic route:** `CompactPowers.lean` proves the `p`-adic Skolem–Mahler–Lech theorem for compact-power Banach-algebra units at any prime `p` using local invertibility and compactness rather than an explicit matrix logarithm.

## 3. Verification

Run `lake build CurveDML && lake env lean PrintAxioms.lean` from `lean/`, and see `comparator/README.md` for sandboxed `lake comparator` verification (standard, `--paranoid`, and standalone `nanoda 0.4.32`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
