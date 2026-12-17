-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import CurveDML.Proofs.PersistentFamily
import CurveDML.Proofs.TreeTransitions
import CurveDML.Proofs.DeterminismAndPostcritical
import CurveDML.Proofs.OrbifoldEulerGap
import CurveDML.Proofs.SpecialClassification
import CurveDML.Proofs.FibreSquareBound
import CurveDML.Proofs.HeightsAndDML
import CurveDML.Proofs.SemigroupReversibility
import CurveDML.Proofs.ConsistencyWitnesses
import CurveDML.Proofs.MainAssemblies

/-!
# Frozen Paper Statements for `CurveDML`

Fourteen top-level declarations (`8` unconditional pure-Mathlib core engines,
`2` constructive consistency witnesses, and `4` conditional main-theorem assemblies)
formalizing *Dynamical Mordell–Lang for curves in products of independent rational
orbits and the common iterate conjecture*.
-/

public section

open scoped BigOperators

namespace CurveDML

set_option linter.unusedVariables false

/-! ### Part 1: 8 Unconditional Pure-Mathlib Core Engines -/

/-- Section 2 (Lemma 2.1 and Equation (5)): Genus-to-degree ratio decay under downward
projections, König diagonal extraction of a persistent compatible sequence in a projective
system of finite sets, pointwise simultaneous-cycle reciprocal inequality
`|1/l₁ - 1/l₂| ≤ 1/l₁ + 1/l₂ - 2/lcm(l₁, l₂)`, and the uniform `4 / d^n` expected
discrepancy bound from Riemann–Hurwitz. -/
theorem lem_2_1_persistent_family_and_reciprocal_cycle_bound :
    (∀ (d j n s a a' g g' : ℕ) (R : ℝ),
      2 ≤ d → j ≤ n → 1 ≤ s → 1 ≤ a → 1 ≤ a' → a' ≤ d ^ j →
      s * a' = d ^ (n - j) * a →
      (s : ℤ) * (2 * (g' : ℤ) - 2) ≤ 2 * (g : ℤ) - 2 →
      0 < R → (2 * (g : ℤ) - 2 : ℝ) ≤ R * (a : ℝ) →
      ((2 * (g' : ℤ) - 2 : ℝ) ≤ R * (a' : ℝ) / ((d : ℝ) ^ (n - j))) ∧
      (R * ((d : ℝ) ^ (2 * j)) < 2 * ((d : ℝ) ^ n) → g' ≤ 1)) ∧
    (∀ (P : ProjectiveSystem) (S : ∀ j, Set (P.F j))
      (depth : ℕ → ℕ) (x : ∀ m, P.F (depth m)),
      (∀ B : ℕ, ∃ m₀, ∀ m ≥ m₀, B ≤ depth m) →
      (∀ j : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ k : ℕ, ∀ hk : j + k = depth m,
        P.projStep j k (hk.symm ▸ x m) ∈ S j) →
      ∃ seq : ∀ j : ℕ, P.F j,
        (∀ j, P.proj j (seq (j + 1)) = seq j) ∧ (∀ j, seq j ∈ S j)) ∧
    (∀ l₁ l₂ : ℕ, 1 ≤ l₁ → 1 ≤ l₂ →
      |(1 : ℝ) / (l₁ : ℝ) - (1 : ℝ) / (l₂ : ℝ)| ≤
        (1 : ℝ) / (l₁ : ℝ) + (1 : ℝ) / (l₂ : ℝ) - (2 : ℝ) / (Nat.lcm l₁ l₂ : ℝ)) ∧
    (∀ (Ω : Type) [Fintype Ω] (d n a : ℕ) (l₁ l₂ : Ω → ℕ),
      1 ≤ d → 1 ≤ a → Fintype.card Ω = d ^ n * a →
      (∀ p, 1 ≤ l₁ p) → (∀ p, 1 ≤ l₂ p) →
      (∑ p : Ω, ((1 : ℝ) / (l₁ p : ℝ) - (1 : ℝ) / (Nat.lcm (l₁ p) (l₂ p) : ℝ))) ≤ 2 * (a : ℝ) →
      (∑ p : Ω, ((1 : ℝ) / (l₂ p : ℝ) - (1 : ℝ) / (Nat.lcm (l₁ p) (l₂ p) : ℝ))) ≤ 2 * (a : ℝ) →
      (∑ p : Ω, |(1 : ℝ) / (l₁ p : ℝ) - (1 : ℝ) / (l₂ p : ℝ)|) / (Fintype.card Ω : ℝ) ≤
        4 / ((d : ℝ) ^ n)) :=
  proof_lem_2_1_persistent_family_and_reciprocal_cycle_bound

/-- Section 3 (Equations (6)–(7), Prefix Bound `2^{-k}`, and Normal-Kernel Orbit
Stabilization `L`): Doubly-stochastic preservation, group-invariance preservation,
uniform `2^{-k}` prefix bound, and telescoping expected-discrepancy bound for the
lazy composite tree transition `J_{k,n}`; plus stabilization of `N_{n,k}`-orbits in an
inverse monodromy tower forcing `G_n`-invariant prefix laws to depend only on the
length-`L` input prefix. -/
theorem sec_3_tree_transitions_prefix_bound_and_kernel_stabilization :
    (∀ (d n k : ℕ) (hk : k ≤ n)
      (K : Fin k → TreeSheet d n → TreeSheet d n → ℝ),
      (∀ i : Fin k, IsDoublyStochastic (K i)) →
      (∀ i : Fin k, ChangesAt ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ (K i)) →
      IsDoublyStochastic (treeJ k K) ∧
      (∀ (u : TreeSheet d n) (w : TreeSheet d k),
        (∑ v ∈ Finset.univ.filter (fun v : TreeSheet d n => takePrefix hk v = w),
          treeJ k K u v) ≤ (1 / 2 : ℝ) ^ k) ∧
      (∀ (φ : TreeSheet d n → ℝ),
        expectedDiscrepancy (treeJ k K) φ ≤
          ∑ i : Fin k, expectedDiscrepancy (K i) φ)) ∧
    (∀ (d n k : ℕ) (G : Type) [Group G] [MulAction G (TreeSheet d n)]
      (K : Fin k → TreeSheet d n → TreeSheet d n → ℝ),
      (∀ (i : Fin k) (g : G) (u v : TreeSheet d n), K i (g • u) (g • v) = K i u v) →
      ∀ (g : G) (u v : TreeSheet d n),
        treeJ k K (g • u) (g • v) = treeJ k K u v) ∧
    (∀ (MT : MonodromyTower) (k : ℕ),
      (∀ m : ℕ,
        Nat.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k m) (MT.T (k + m))) ≤
          Fintype.card (MT.G k)) ∧
      (∃ L : ℕ, ∀ (n : ℕ) (x y : MT.T ((k + L) + n)),
        MT.projTStep (k + L) n x = MT.projTStep (k + L) n y →
        (∃ g : MT.G ((k + L) + n),
          MT.projGStep k L (MT.projGStep (k + L) n g) = 1 ∧ g • x = y) ∧
        (∀ (F : MT.T ((k + L) + n) → MT.T k → ℝ),
          (∀ (g : MT.G ((k + L) + n)) (u : MT.T ((k + L) + n)) (w : MT.T k),
            F (g • u) (MT.projGStep k L (MT.projGStep (k + L) n g) • w) = F u w) →
          ∀ w : MT.T k, F x w = F y w))) :=
  proof_sec_3_tree_transitions_prefix_bound_and_kernel_stabilization

/-- Section 4 (Lemma 4.1, Equations (8)–(9), Finiteness of `P`, and Exceptional Points):
Quantitative `8 d^{L+k} M₀^2 ∑ d^{-(n-i)}` concentration bound on conditional length
disagreement, almost-sure constancy of monotone bounded integer limits from subsequential
convergence in probability, the four-point bound `|W| ≤ 4` from Equation (8), finiteness
of critical forward orbits and of the postcritical set `P` from Equation (9), and the
characterization of finite backward-invariant (exceptional) sets as periodic totally
ramified cycles. -/
theorem lem_4_1_determinism_four_point_bound_and_postcritical_finiteness :
    (∀ (d n L k M₀ : ℕ) (hkl : k ≤ L) (hLn : L ≤ n)
      (J : TreeSheet d n → TreeSheet d n → ℝ)
      (l : TreeSheet d n → ℕ)
      (good : Finset (TreeSheet d k)) (goodVal : TreeSheet d k → ℕ),
      2 ≤ d → 1 ≤ M₀ →
      IsDoublyStochastic J →
      (∀ u, 1 ≤ l u ∧ l u ≤ M₀) →
      (∀ v, takePrefix (Nat.le_trans hkl hLn) v ∈ good →
        l v = goodVal (takePrefix (Nat.le_trans hkl hLn) v)) →
      (∀ u, (1 / 2 : ℝ) ≤
        ∑ w ∈ good,
          ∑ v ∈ Finset.univ.filter
            (fun v : TreeSheet d n => takePrefix (Nat.le_trans hkl hLn) v = w), J u v) →
      (∀ u₁ u₂ w, takePrefix hLn u₁ = takePrefix hLn u₂ →
        (∑ v ∈ Finset.univ.filter
            (fun v : TreeSheet d n => takePrefix (Nat.le_trans hkl hLn) v = w), J u₁ v) =
        (∑ v ∈ Finset.univ.filter
            (fun v : TreeSheet d n => takePrefix (Nat.le_trans hkl hLn) v = w), J u₂ v)) →
      expectedDiscrepancy J (fun u => (1 : ℝ) / (l u : ℝ)) ≤
        4 * ∑ i : Fin k, (1 : ℝ) / ((d : ℝ) ^ (n - i.1)) →
      ∀ pL : TreeSheet d L,
        ∃ ℓ₀ : ℕ, 1 ≤ ℓ₀ ∧ ℓ₀ ≤ M₀ ∧
          ((Finset.univ.filter (fun u : TreeSheet d n =>
            takePrefix hLn u = pL ∧ l u ≠ ℓ₀)).card : ℝ) / ((d : ℝ) ^ (n - L)) ≤
          8 * ((d : ℝ) ^ (L + k)) * ((M₀ : ℝ) ^ 2) *
            ∑ i : Fin k, (1 : ℝ) / ((d : ℝ) ^ (n - i.1))) ∧
    (∀ (Ω : Type) (P : FinitelyAdditiveProb Ω)
      (hcont : ∀ A : ℕ → Set Ω, Monotone A →
        ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, P.μ (⋃ m, A m) - P.μ (A n) < ε)
      (R : ℕ → Ω → ℕ) (M₀ ℓ₀ : ℕ) (sub : ℕ → ℕ),
      (∀ j ω, 1 ≤ R j ω ∧ R j ω ≤ M₀) →
      (∀ j ω, R j ω ≤ R (j + 1) ω) →
      (∀ B, ∃ m₀, ∀ m ≥ m₀, B ≤ sub m) →
      (∀ ε : ℝ, 0 < ε → ∃ m₀, ∀ m ≥ m₀, P.μ {ω | R (sub m) ω ≠ ℓ₀} < ε) →
      ∃ R_inf : Ω → ℕ,
        (∀ ω, ∃ j₀, ∀ j ≥ j₀, R j ω = R_inf ω) ∧
        P.μ {ω | R_inf ω = ℓ₀} = 1) ∧
    (∀ (X : Type) (W : Finset X) (ν : X → ℕ) (d : ℕ),
      2 ≤ d → (∀ w ∈ W, 2 ≤ ν w) →
      (∀ ε : ℝ, 0 < ε → ∃ j : ℕ,
        (∑ w ∈ W, ((1 : ℝ) - (1 : ℝ) / (ν w : ℝ) - ε)) ≤ 2 - 2 / ((d : ℝ) ^ j)) →
      W.card ≤ 4) ∧
    (∀ (X : Type) (f : X → X) (U : Set X) (ν e : X → ℕ),
      (∀ z ∈ U, f z ∈ U) →
      (∀ z ∈ U, 1 ≤ ν z) →
      (∀ z ∈ U, ν (f z) = e z * ν z) →
      Set.Finite {w ∈ U | 1 < ν w} →
      (∀ c ∈ U, 2 ≤ e c → Set.Finite {y : X | ∃ m : ℕ, 1 ≤ m ∧ f^[m] c = y}) ∧
      (∀ Crit : Finset X, (∀ c ∈ Crit, c ∈ U ∧ 2 ≤ e c) →
        Set.Finite (⋃ c ∈ Crit, {y : X | ∃ m : ℕ, 1 ≤ m ∧ f^[m] c = y}))) ∧
    (∀ (X : Type) [DecidableEq X] (f : X → X) (e : X → ℕ) (d : ℕ)
      (fib : X → Finset X) (E : Finset X),
      2 ≤ d → E.Nonempty →
      (∀ z, 1 ≤ e z) →
      (∀ w z, z ∈ fib w ↔ f z = w) →
      (∀ w, ∑ z ∈ fib w, e z = d) →
      (∀ z, f z ∈ E → z ∈ E) →
      Set.BijOn f (E : Set X) (E : Set X) ∧
      (∀ z ∈ E, e z = d) ∧
      (∀ z ∈ E, ∃ p : ℕ, 1 ≤ p ∧ f^[p] z = z)) :=
  proof_lem_4_1_determinism_four_point_bound_and_postcritical_finiteness

/-- Sections 5–6 (Lemma 5.1, Equation (13), Universal Hurwitz `-1/42` Gap, Parabolic
Orbifold Classification, and Block-Factorization Contradiction): Connected-component
lower bound `≥ 2^n`, edge-constancy of truncated low/high and finite-limit labels,
the exact orbifold Riemann–Hurwitz identity `2 = D · χ + Δ`, the universal Hurwitz
negative-Euler-characteristic gap `χ < 0 → χ ≤ -1/42`, complete classification of all
parabolic orbifolds `χ = 0` (with `0`, `1`, or `2` infinite weights), and the asymptotic
contradiction from `D_n ≥ 2^n` and `3 ≤ Δ_n ≤ C_Δ`. -/
theorem lem_5_1_and_sec_6_orbifold_euler_gap_and_block_contradiction :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (adj : V → V → Prop)
      (J : V → V → ℝ) (n : ℕ),
      IsStochastic J →
      (∀ u v, 0 < J u v → SameComponent adj u v) →
      (∀ u v, J u v ≤ (1 / 2 : ℝ) ^ n) →
      ∀ u : V, 2 ^ n ≤ Nat.card {v : V // SameComponent adj u v}) ∧
    (∀ (V : Type) [Fintype V] (adj : V → V → Prop) (lab : V → OrbWeight),
      (∀ u v, adj u v →
        (∃ (τ : ℕ), 1 ≤ τ ∧
          (∀ w : V, match lab w with | .fin m => m < τ | .infty => True) ∧
          (∀ ε : ℝ, 0 < ε → ∃ l₁ l₂ : ℕ, 1 ≤ l₁ ∧ 1 ≤ l₂ ∧
            (match lab u with | .fin m => l₁ = m | .infty => τ ≤ l₁) ∧
            (match lab v with | .fin m => l₂ = m | .infty => τ ≤ l₂) ∧
            |(1 : ℝ) / (l₁ : ℝ) - (1 : ℝ) / (l₂ : ℝ)| < ε)) ∨
        (∃ (L₁ L₂ : ℕ), 1 ≤ L₁ ∧ 1 ≤ L₂ ∧
          lab u = OrbWeight.fin L₁ ∧ lab v = OrbWeight.fin L₂ ∧
          ∀ ε : ℝ, 0 < ε → |(1 : ℝ) / (L₁ : ℝ) - (1 : ℝ) / (L₂ : ℝ)| < ε)) →
      ∀ u v, SameComponent adj u v → lab u = lab v) ∧
    (∀ (X Y : Type) [DecidableEq X] [DecidableEq Y]
      (V : X → Y) (e : X → ℕ) (m : Y → OrbWeight) (D : ℕ)
      (F : Finset Y) (E : Finset X),
      1 ≤ D →
      (∀ u ∈ F, (E.filter (fun z => V z = u)).sum e = D) →
      (∀ z ∈ E, V z ∈ F) →
      (∑ z ∈ E, ((e z : ℚ) - 1)) = 2 * (D : ℚ) - 2 →
      (2 : ℚ) =
        (D : ℚ) * (2 - ∑ u ∈ F, ((1 : ℚ) - (m u).invQ)) +
        ∑ z ∈ E, ((1 : ℚ) - (m (V z)).divQ (e z))) ∧
    (∀ W : Multiset OrbWeight, (∀ w ∈ W, w.IsMarked) →
      (orbEuler W < 0 → orbEuler W ≤ -(1 / 42 : ℚ)) ∧
      (orbEuler W = 0 →
        (W.count OrbWeight.infty = 2 ∧ W = {OrbWeight.infty, OrbWeight.infty}) ∨
        (W.count OrbWeight.infty = 1 ∧ W = {OrbWeight.infty, OrbWeight.fin 2, OrbWeight.fin 2}) ∨
        (W.count OrbWeight.infty = 0 ∧ IsParabolicFiniteSignature W))) ∧
    (∀ (C_Δ : ℚ) (N₀ : ℕ),
      ¬ (∀ n ≥ N₀,
        ∃ (D : ℕ) (W : Multiset OrbWeight) (Δ : ℚ),
          2 ^ n ≤ D ∧
          (∀ w ∈ W, w.IsMarked) ∧
          3 ≤ Δ ∧ Δ ≤ C_Δ ∧
          (2 : ℚ) = (D : ℚ) * orbEuler W + Δ)) :=
  proof_lem_5_1_and_sec_6_orbifold_euler_gap_and_block_contradiction

/-- Section 6 (Direct Classification of Monomial and Signed Chebyshev Maps over `ℂ[X]`):
Orbifold Euler characteristic vanishing `(d - 1) χ = 0 → χ = 0` from Equation (13),
monomial scaling conjugacy removing any nonzero coefficient `c ∈ ℂ×` from `c z^{±d}`,
even-multiplicity square factorization `f(X)^2 - 1 = (X^2 - 1) g(X)^2` for polynomials
whose off-`{±1}` roots of `f^2 - 1` have even multiplicity, and the Laurent-unit
classification forcing `f = ±T_d` (`Polynomial.Chebyshev.T ℂ d`). -/
theorem sec_6_special_classification_monomial_and_signed_chebyshev :
    (∀ (d : ℕ) (χ : ℚ), 2 ≤ d → (2 : ℚ) = (d : ℚ) * χ + (2 - χ) → χ = 0) ∧
    (∀ (d : ℕ) (c : ℂ), 2 ≤ d → c ≠ 0 →
      (∃ l : ℂ, l ≠ 0 ∧ ∀ z : ℂ, l⁻¹ * (c * (l * z) ^ d) = z ^ d) ∧
      (∃ l : ℂ, l ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 → l⁻¹ * (c * (l * z)⁻¹ ^ d) = z⁻¹ ^ d)) ∧
    (∀ (f : Polynomial ℂ),
      2 ≤ f.natDegree →
      f.eval 1 ^ 2 = 1 →
      f.eval (-1) ^ 2 = 1 →
      Odd ((f ^ 2 - 1).rootMultiplicity 1) →
      Odd ((f ^ 2 - 1).rootMultiplicity (-1)) →
      (∀ z : ℂ, z ≠ 1 → z ≠ -1 → Even ((f ^ 2 - 1).rootMultiplicity z)) →
      ∃ g : Polynomial ℂ, f ^ 2 - 1 = (Polynomial.X ^ 2 - 1) * g ^ 2) ∧
    (∀ (d : ℕ) (f g : Polynomial ℂ),
      1 ≤ d → f.natDegree = d →
      f ^ 2 - 1 = (Polynomial.X ^ 2 - 1) * g ^ 2 →
      f = Polynomial.Chebyshev.T ℂ d ∨ f = -Polynomial.Chebyshev.T ℂ d) :=
  proof_sec_6_special_classification_monomial_and_signed_chebyshev

/-- Section 7 (Equations (14)–(15) and Uniform Degree Sum Bound `b ≤ 2 q d^k`):
Cauchy–Schwarz lower bound `∑ b_j^2 ≥ b^2 / q` on equal-image ordered fibre pairs,
the local fibre-product ramification inequality `j - gcd(i, j) ≤ i(j - 1)`, and the
uniform projection-degree sum bounds `b ≤ 2 q d^k` and `a ≤ 2 p c d^k` deduced from
`M(ab/q - a d^k) ≤ C₀ ab` once `M > 2 q C₀`. -/
theorem sec_7_fibre_square_degree_sum_bound :
    (∀ (q : ℕ) (s : Fin q → ℝ), 1 ≤ q →
      (∑ j : Fin q, s j) ^ 2 ≤ (q : ℝ) * ∑ j : Fin q, (s j) ^ 2) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → j - Nat.gcd i j ≤ i * (j - 1)) ∧
    (∀ (d k p q D E a b l : ℕ) (c C₀ M : ℝ),
      2 ≤ d → 1 ≤ p → 1 ≤ q → 1 ≤ D → 1 ≤ E → 1 ≤ a → 1 ≤ b →
      1 ≤ c → 0 ≤ C₀ → 2 * (q : ℝ) * C₀ < M →
      (D : ℝ) ≤ c * (E : ℝ) → (E : ℝ) ≤ c * (D : ℝ) →
      D * a = p * l → E * b = q * l →
      M * ((a : ℝ) * (b : ℝ) / (q : ℝ) - (a : ℝ) * ((d : ℝ) ^ k)) ≤
        C₀ * (a : ℝ) * (b : ℝ) →
      (b : ℝ) ≤ 2 * (q : ℝ) * ((d : ℝ) ^ k) ∧
      (a : ℝ) ≤ 2 * (p : ℝ) * c * ((d : ℝ) ^ k)) :=
  proof_sec_7_fibre_square_degree_sum_bound

/-- Sections 8–9 (Heights Eq. (16), Finiteness, Periodicity Pigeonhole, and DML Algebra):
Canonical height existence, functional equation, error bound, nonnegativity, and Northcott
positivity on infinite orbits; linear-vs-nonlinear height incompatibility; Bézout
finite-choice curve finiteness; comparable-degree coordinate divergence and periodicity
pigeonhole; comparable-degree tuple construction `m_i(T) = ⌊T / log d_i⌋`; Equation (17)
residual-box finiteness; single-coordinate hit structure, product/union closure, and
single-time diagonal intersection of translated subgroup sets; the `(x + 1, 2y)` non-example;
affine-to-endomorphism conjugation; and `p`-adic matrix order and convergence radius
`p^{-1} < p^{-1/(p-1)}` for primes `p > 2`. -/
theorem sec_8_and_9_heights_finiteness_and_dml_structure :
    (∀ (X : Type) (f : X → X) (h₁ : X → ℝ) (d : ℕ) (C : ℝ),
      2 ≤ d → 0 ≤ C → HasHeightScaling f h₁ d C →
      ∃ h_hat : X → ℝ,
        (∀ z, h_hat (f z) = (d : ℝ) * h_hat z) ∧
        (∀ z j, |h₁ (f^[j] z) - ((d : ℝ) ^ j) * h_hat z| ≤ C / ((d : ℝ) - 1)) ∧
        ((∃ B : ℝ, ∀ z, B ≤ h₁ z) → ∀ z, 0 ≤ h_hat z) ∧
        (∀ z, HasOrbitNorthcott f h₁ z →
          Set.Infinite {y : X | ∃ n : ℕ, f^[n] z = y} → 0 < h_hat z)) ∧
    (∀ (X : Type) (f₁ f₂ : X → X) (h₁ : X → ℝ) (d₁ : ℕ) (C₁ C₂ α β : ℝ) (a₁ a₂ : X),
      2 ≤ d₁ → 0 ≤ C₁ → 0 ≤ C₂ → 0 < α →
      HasHeightScaling f₁ h₁ d₁ C₁ →
      HasHeightScaling f₂ h₁ 1 C₂ →
      HasOrbitNorthcott f₁ h₁ a₁ →
      Set.Infinite {y : X | ∃ n : ℕ, f₁^[n] a₁ = y} →
      Set.Finite {n : ℕ | h₁ (f₁^[n] a₁) ≤ α * h₁ (f₂^[n] a₂) + β}) ∧
    (∀ (CurveT PtT : Type) (N B : ℕ)
      (W : Fin N → Finset PtT)
      (chooseVal : CurveT → ∀ j : Fin N, {w : PtT // w ∈ W j})
      (Fam : Set CurveT),
      B < N →
      (∀ Y₁ ∈ Fam, ∀ Y₂ ∈ Fam, Y₁ ≠ Y₂ →
        Nat.card {j : Fin N // chooseVal Y₁ j = chooseVal Y₂ j} ≤ B) →
      Set.Finite Fam) ∧
    (∀ (r : ℕ) (d : Fin r → ℕ) (c : ℝ) (seq : ℕ → Fin r → ℕ),
      (∀ i, 2 ≤ d i) → 1 ≤ c →
      Function.Injective seq →
      (∀ m, IsComparableTuple d c (seq m)) →
      (∀ B : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ i, B ≤ seq m i) ∧
      (∀ (Y : Type) (S : Set Y) (lab : ℕ → Y),
        Set.Finite S → (∀ m, lab m ∈ S) →
        ∃ m₁ m₂ : ℕ, lab m₁ = lab m₂ ∧ ∀ i, seq m₁ i < seq m₂ i)) ∧
    (∀ (r : ℕ) (d : Fin r → ℕ),
      1 ≤ r → (∀ i, 2 ≤ d i) →
      ∃ (c : ℝ) (seq : ℕ → Fin r → ℕ),
        1 ≤ c ∧ Function.Injective seq ∧
        (∀ m i, 1 ≤ seq m i) ∧
        (∀ m, IsComparableTuple d c (seq m))) ∧
    (∀ (r : ℕ) (t : Fin r → ℕ) (C : ℝ) (S : Set (Fin r → ℕ)),
      1 ≤ r → (∀ i, 0 < t i) → 0 ≤ C →
      (∀ n ∈ S, (fun i => n i + t i) ∈ S) →
      (∀ n ∈ S, ∀ i j : Fin r,
        |(n i : ℝ) / (t i : ℝ) - (n j : ℝ) / (t j : ℝ)| ≤ C) →
      IsFiniteUnionBasicHitSets S) ∧
    (∀ (X : Type) (f : X → X) (a c : X),
      IsFiniteUnionArithProgAndFinite {n : ℕ | f^[n] a = c}) ∧
    (∀ (r : ℕ) (S : Set (Fin r → ℕ)),
      IsFiniteUnionBasicHitSets S →
      IsFiniteUnionArithProgAndFinite {n : ℕ | (fun _ : Fin r => n) ∈ S}) ∧
    (∀ (r₁ r₂ : ℕ) (S₁ : Set (Fin r₁ → ℕ)) (S₂ : Set (Fin r₂ → ℕ)),
      IsFiniteUnionBasicHitSets S₁ → IsFiniteUnionBasicHitSets S₂ →
      IsFiniteUnionBasicHitSets
        {n : Fin (r₁ + r₂) → ℕ |
          (fun i : Fin r₁ => n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right r₁ r₂)⟩) ∈ S₁ ∧
          (fun j : Fin r₂ => n ⟨r₁ + j.1, Nat.add_lt_add_left j.2 r₁⟩) ∈ S₂}) ∧
    (¬ IsFiniteUnionBasicHitSets
      {n : Fin 2 → ℕ | ∃ m : ℕ, n 0 = 2 ^ m ∧ n 1 = m}) ∧
    (∀ (G : Type) [AddCommGroup G] (φ : G →+ G) (b : G),
      Function.Surjective (fun x => φ x - x) →
      ∃ x₀ : G, ∀ x : G, φ (x + x₀) + b = φ x + x₀) ∧
    (∀ (R : Type) [CommRing R] [Fintype R] (m : ℕ)
      (T : Matrix.GeneralLinearGroup (Fin m) R),
      ∃ q : ℕ, 1 ≤ q ∧ T ^ q = 1) ∧
    (∀ p : ℕ, Nat.Prime p → 2 < p →
      ((p : ℝ) ^ (-1 : ℝ)) < ((p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)))) :=
  proof_sec_8_and_9_heights_finiteness_and_dml_structure

/-- Section 10 (Theorem C Semigroup Equivalences and `(z^2, z^3)` Counterexample):
Implication `(1) → (2) → (3)` from two-sided to left invariant means to left reversibility,
`(4) → (3)` and `(4) → (5)` from pairwise common iterates to left reversibility and
centralizer containment, transitivity of common iterates, and the special-map counterexample
`A(z) = z^2`, `B(z) = z^3` having rational parametrizations for all `A^n(x) = B^m(y)` yet
no common positive iterate. -/
theorem sec_10_semigroup_reversibility_and_special_counterexample :
    (∀ (X : Type) (S : MapSemigroup X),
      ((∃ m : FinitelyAdditiveProb S.carrier, IsTwoSidedInvariantMean S m) →
        (∃ m : FinitelyAdditiveProb S.carrier, IsLeftInvariantMean S m)) ∧
      ((∃ m : FinitelyAdditiveProb S.carrier, IsLeftInvariantMean S m) →
        IsLeftReversible S) ∧
      ((∀ A ∈ S.carrier, ∀ B ∈ S.carrier, HasCommonIterate A B) →
        IsLeftReversible S) ∧
      (∀ P ∈ S.carrier,
        (∀ A ∈ S.carrier, ∀ B ∈ S.carrier, HasCommonIterate A B) →
        InCentralizerUnion S P)) ∧
    (∀ (X : Type) (P A B : X → X),
      HasCommonIterate P A → HasCommonIterate P B → HasCommonIterate A B) ∧
    ((∀ k l : ℕ, 0 < k → 0 < l →
        (fun z : ℂ => z ^ 2)^[k] ≠ (fun z : ℂ => z ^ 3)^[l]) ∧
     (∀ n m : ℕ, 0 < n → 0 < m →
        ∀ t : ℂ,
          (fun z : ℂ => z ^ 2)^[n] (t ^ (3 ^ m)) =
          (fun z : ℂ => z ^ 3)^[m] (t ^ (2 ^ n)))) :=
  proof_sec_10_semigroup_reversibility_and_special_counterexample

/-! ### Part 2: 2 Constructive Consistency / Non-Vacuity Witnesses -/

/-- Constructive non-vacuity witness showing that every individual external interface
structure (`RationalMapSpace`, `TheoremDInterface`, `TheoremBInterface`, `TheoremAInterface`,
`TheoremCInterface`) is inhabited by an explicit concrete mathematical model containing both
special and nonspecial nonlinear maps of degree `≥ 2`. -/
theorem nv_individual_curve_dml_interfaces :
    (∃ R : RationalMapSpace,
      (∃ f : R.Map, 2 ≤ R.deg f ∧ ¬ R.isSpecial f) ∧
      (∃ g : R.Map, 2 ≤ R.deg g ∧ R.isSpecial g)) ∧
    (∃ R : RationalMapSpace, Nonempty (TheoremDInterface R)) ∧
    (∃ R : RationalMapSpace, Nonempty (TheoremBInterface R)) ∧
    (∃ R : RationalMapSpace, Nonempty (TheoremAInterface R)) ∧
    (∃ R : RationalMapSpace, Nonempty (TheoremCInterface R)) :=
  proof_nv_individual_curve_dml_interfaces

/-- Constructive joint consistency witness showing that the full combined paper interface
`TheoremCInterface R` (extending `TheoremAInterface`, `TheoremBInterface`, and
`TheoremDInterface`) is simultaneously inhabited on a concrete model containing both
nonspecial and special maps of degree `≥ 2` and a nontrivial semigroup containing a
nonspecial map. -/
theorem nv_joint_curve_dml_framework :
    ∃ (R : RationalMapSpace) (_ : TheoremCInterface R),
      (∃ f : R.Map, 2 ≤ R.deg f ∧ ¬ R.isSpecial f) ∧
      (∃ g : R.Map, 2 ≤ R.deg g ∧ R.isSpecial g) :=
  proof_nv_joint_curve_dml_framework

/-! ### Part 3: 4 Conditional Paper-Level Main Theorem Assemblies -/

/-- Theorem D (Uniform self-fibre-product genus growth, Sections 2–6):
For any nonspecial rational map `f` of degree `≥ 2`, the ratio `(2g(C) - 2) / a(C)` over
new components `C` of `f^n(x) = f^n(y)` (`f^{n-1}(x) ≠ f^{n-1}(y)` generically) tends to
`+∞` uniformly as `n → ∞`, proved from the unconditional engines of Sections 2–6 together
with `TheoremDInterface`. -/
theorem thm_D_uniform_self_fibre_product_genus_growth
    (R : RationalMapSpace) (I : TheoremDInterface R)
    (f : R.Map) (hdeg : 2 ≤ R.deg f) (hns : ¬ R.isSpecial f) :
    ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ C : (I.selfSys f).F n,
      M * (I.compProjDeg f n C : ℝ) ≤ (2 * (I.compGenus f n C : ℤ) - 2 : ℤ) :=
  proof_thm_D_uniform_self_fibre_product_genus_growth R I f hdeg hns

/-- Theorem B (Geometric characterization of periodic curves and dimension-two degree sum
bound & finiteness, Sections 7–8):
(1) For `r = 2`, degree-`≥ 2` maps with at least one nonspecial, dominant `C`, and any
`c ≥ 1`, `h : ℕ`, the sums of both projection degrees over all genus-`≤ h` inverse
components at comparable tuples are uniformly bounded, and only finitely many distinct
such curves occur over all comparable tuples.
(2) For `r ≥ 2`, degree-`≥ 2` maps with at least one nonspecial, and dominant `C`,
`C` is periodic under a positive tuple `t` (`F_t(C) = C`) if and only if there exist
`c ≥ 1`, `h : ℕ`, and an infinite sequence of distinct comparable tuples `n_m` each
admitting an inverse component of genus `≤ h`. -/
theorem thm_B_geometric_characterization_of_periodic_curves
    (R : RationalMapSpace) (I : TheoremBInterface R) :
    (∀ (f : Fin 2 → R.Map) (C : I.Curve 2) (c : ℝ) (h : ℕ),
      2 ≤ R.deg (f 0) → 2 ≤ R.deg (f 1) →
      (¬ R.isSpecial (f 0) ∨ ¬ R.isSpecial (f 1)) →
      I.dominatesAll C → 1 ≤ c →
      (∃ B₀ : ℕ, ∀ n : Fin 2 → ℕ,
        IsComparableTuple (fun i => R.deg (f i)) c n →
        I.degSum1 f n C h ≤ B₀ ∧ I.degSum2 f n C h ≤ B₀) ∧
      Set.Finite {Y : I.Curve 2 |
        ∃ n : Fin 2 → ℕ,
          IsComparableTuple (fun i => R.deg (f i)) c n ∧
          Y ∈ I.invComp f n C ∧ I.curveGenus Y ≤ h}) ∧
    (∀ (r : ℕ) (f : Fin r → R.Map) (C : I.Curve r),
      2 ≤ r → (∀ i, 2 ≤ R.deg (f i)) →
      (∃ i₀ : Fin r, ¬ R.isSpecial (f i₀)) →
      I.dominatesAll C →
      ((∃ t : Fin r → ℕ, (∀ i, 0 < t i) ∧ I.isPeriodic f t C) ↔
       (∃ (c : ℝ) (h : ℕ) (seq : ℕ → Fin r → ℕ),
         1 ≤ c ∧ Function.Injective seq ∧
         (∀ m, IsComparableTuple (fun i => R.deg (f i)) c (seq m)) ∧
         (∀ m, ∃ Y ∈ I.invComp f (seq m) C, I.curveGenus Y ≤ h)))) :=
  proof_thm_B_geometric_characterization_of_periodic_curves R I

/-- Theorem A (Independent-time and single-time dynamical Mordell–Lang for dominant curves
in `(ℙ¹)^r` with infinite coordinate orbits, Section 9; the reduction steps from general
dimension-`≤ 1` algebraic sets and preperiodic orbits are formalized unconditionally in
`sec_8_and_9_heights_finiteness_and_dml_structure`):
(1) For `r ≥ 2`, all `deg f_i ≥ 2`, a dominant curve `C`, and a starting point `a` with
infinite coordinate orbits, the independent-time hit set `{n ∈ ℕ^r : F_n(a) ∈ C}` is a
finite union of translated subgroup intersections `u + (H ∩ ℕ^r)`.
(2) For common iteration time `n ∈ ℕ` with arbitrary degrees `≥ 1`, a dominant curve `C`,
and infinite coordinate orbits (covering all nonlinear, mixed nonlinear and linear, and
all linear cases), the hit set `{n ∈ ℕ : F_{(n,...,n)}(a) ∈ C}` is a finite union of
arithmetic progressions and a finite set. -/
theorem thm_A_independent_time_and_single_time_dml
    (R : RationalMapSpace) (I : TheoremAInterface R) :
    (∀ (r : ℕ) (f : Fin r → R.Map) (C : I.Curve r) (a : Fin r → R.Pt),
      2 ≤ r → (∀ i, 2 ≤ R.deg (f i)) → I.dominatesAll C →
      (∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y}) →
      IsFiniteUnionBasicHitSets {n : Fin r → ℕ | evalMulti R f n a ∈ I.curvePoints C}) ∧
    (∀ (r : ℕ) (f : Fin r → R.Map) (C : I.Curve r) (a : Fin r → R.Pt),
      2 ≤ r → (∀ i, 1 ≤ R.deg (f i)) → I.dominatesAll C →
      (∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y}) →
      IsFiniteUnionArithProgAndFinite
        {n : ℕ | evalMulti R f (fun _ => n) a ∈ I.curvePoints C}) :=
  proof_thm_A_independent_time_and_single_time_dml R I

/-- Theorem C (Common Iterate Conjecture, geometric low-genus conjecture, and Pakovich's
five-way semigroup equivalence for Conjectures 4.2, 4.3, 4.4, and 5.1, Section 10):
(1) Infinite intersection of two forward orbits of degree-`≥ 2` rational maps `A, B`
implies `A^k = B^l` for some `k, l > 0`.
(2) If every curve `A^n(x) = B^m(y)` (`n, m > 0`) has a component of genus `≤ 1`, then
either both `A, B` are special or `A^k = B^l` for some `k, l > 0`.
(3) For a semigroup `S` of degree-`≥ 2` rational maps containing a nonspecial element,
existence of a two-sided invariant mean, existence of a left invariant mean, left
reversibility, pairwise common iterates, and containment in `⋃_{m ≥ 1} C(P^m)` for some
nonspecial `P` of degree `≥ 2` are all pairwise equivalent. -/
theorem thm_C_common_iterate_and_pakovich_semigroup_equivalences
    (R : RationalMapSpace) (I : TheoremCInterface R) :
    (∀ (A B : R.Map) (x₀ y₀ : R.Pt),
      2 ≤ R.deg A → 2 ≤ R.deg B →
      Set.Infinite ({z : R.Pt | ∃ n : ℕ, (R.eval A)^[n] x₀ = z} ∩
                    {z : R.Pt | ∃ m : ℕ, (R.eval B)^[m] y₀ = z}) →
      ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ R.iter A k = R.iter B l) ∧
    (∀ (A B : R.Map),
      2 ≤ R.deg A → 2 ≤ R.deg B →
      (∀ n m : ℕ, 0 < n → 0 < m →
        ∃ C ∈ I.invComp (fun i => if i = 0 then A else B)
                (fun i => if i = 0 then n else m) I.diagCurve,
          I.curveGenus C ≤ 1) →
      (R.isSpecial A ∧ R.isSpecial B) ∨
      (∃ k l : ℕ, 0 < k ∧ 0 < l ∧ R.iter A k = R.iter B l)) ∧
    (∀ (S : MapSemigroup R.Pt),
      (∀ g ∈ S.carrier, ∃ f : R.Map, 2 ≤ R.deg f ∧ R.eval f = g) →
      (∃ P : R.Map, 2 ≤ R.deg P ∧ ¬ R.isSpecial P ∧ R.eval P ∈ S.carrier) →
      let c1 : Prop := ∃ m : FinitelyAdditiveProb S.carrier, IsTwoSidedInvariantMean S m
      let c2 : Prop := ∃ m : FinitelyAdditiveProb S.carrier, IsLeftInvariantMean S m
      let c3 : Prop := IsLeftReversible S
      let c4 : Prop := ∀ A ∈ S.carrier, ∀ B ∈ S.carrier, HasCommonIterate A B
      let c5 : Prop := ∃ P : R.Map, 2 ≤ R.deg P ∧ ¬ R.isSpecial P ∧
        InCentralizerUnion S (R.eval P)
      (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) ∧ (c4 ↔ c5)) :=
  proof_thm_C_common_iterate_and_pakovich_semigroup_equivalences R I

end CurveDML
