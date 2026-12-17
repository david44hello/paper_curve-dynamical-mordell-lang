-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Logic.Relation
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Core Definitions for Dynamical Mordell–Lang for Curves and Common Iterates

Defines the mathematical structures, combinatorial/algebraic primitives, and explicit
external-literature interfaces for formalizing:
* Section 2 (Lemma 2.1 projective-system extraction and Eq. (5) reciprocal-cycle bound),
* Section 3 (lazy tree transitions `J_{k,n}`, `2^{-k}` prefix bound, Eq. (7), and
  normal-kernel orbit stabilization `L`),
* Section 4 (Lemma 4.1 quantitative concentration, Eq. (8) four-point bound, Eq. (9)
  postcritical finiteness, and exceptional-set characterization),
* Sections 5–6 (Lemma 5.1 label constancy, Eq. (13) exact orbifold Riemann–Hurwitz identity,
  the universal Hurwitz `-1/42` orbifold Euler characteristic gap, parabolic orbifold
  classification, monomial scaling conjugacy, and signed Chebyshev polynomial classification),
* Section 7 (fibre-square Cauchy–Schwarz, local ramification bound, and uniform degree sum
  bound `b ≤ 2 q d^k`),
* Sections 8–9 (Moriwaki canonical height telescoping and Northcott positivity, linear vs.
  nonlinear incompatibility, Bézout finite-choice finiteness, periodicity pigeonhole,
  translated subgroup intersections, Eq. (17) residual box, single-time diagonal reduction,
  affine-to-endomorphism conjugation, and `p`-adic matrix order / radius lemmas),
* Section 10 (semigroup invariant means, left reversibility, common iterates, centralizers,
  and the `(z^2, z^3)` special counterexample),
* Conditional paper-level assemblies of Theorems D, B, A, and C.
-/

@[expose] public section

open scoped BigOperators

namespace CurveDML

/-! ### Section 2: Projective Systems of Finite Sets -/

/-- A projective system of finite types indexed by depth `j : ℕ`, modeling the components
of iterated self fibre products `f^j(x) = f^j(y)` under `(f, f)`. -/
structure ProjectiveSystem where
  F : ℕ → Type
  instFinite : ∀ j, Finite (F j)
  proj : ∀ j, F (j + 1) → F j

attribute [instance] ProjectiveSystem.instFinite

/-- Iterated downward projection from depth `j + k` to depth `j`. -/
def ProjectiveSystem.projStep (P : ProjectiveSystem) (j : ℕ) :
    (k : ℕ) → P.F (j + k) → P.F j
  | 0, x => x
  | k + 1, x => P.projStep j k (P.proj (j + k) x)

/-! ### Section 3: Tree Sheets, Doubly-Stochastic Transitions, and Monodromy Towers -/

/-- The `d^n` sheets at depth `n` of a regular `d`-ary rooted inverse tree. -/
abbrev TreeSheet (d n : ℕ) : Type := Fin n → Fin d

/-- Truncate a depth-`n` sheet to its length-`k` prefix (`k ≤ n`). -/
def takePrefix {d n k : ℕ} (hk : k ≤ n) (u : TreeSheet d n) : TreeSheet d k :=
  fun i => u ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- Row-stochastic Markov kernel on a finite type `V`. -/
def IsStochastic {V : Type*} [Fintype V] (K : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ K u v) ∧ (∀ u, ∑ v, K u v = 1)

/-- Doubly-stochastic (uniform-marginal-preserving) Markov kernel on a finite type `V`. -/
def IsDoublyStochastic {V : Type*} [Fintype V] (K : V → V → ℝ) : Prop :=
  IsStochastic K ∧ (∀ v, ∑ u, K u v = 1)

/-- A tree transition `K` acts inside depth-`i` subtrees and changes coordinate `i`. -/
def ChangesAt {d n : ℕ} (i : Fin n) (K : TreeSheet d n → TreeSheet d n → ℝ) : Prop :=
  ∀ u v, 0 < K u v → (∀ r : Fin n, r.1 < i.1 → v r = u r) ∧ v i ≠ u i

/-- Matrix/kernel composition `(A * B)(u, w) = ∑ v, A(u, v) * B(v, w)`. -/
noncomputable def matMul {V : Type*} [Fintype V] (A B : V → V → ℝ) (u w : V) : ℝ :=
  ∑ v, A u v * B v w

/-- Lazy transition `(1/2) I + (1/2) K` using a fair coin between identity and `K`. -/
noncomputable def lazyKernel {V : Type*} [DecidableEq V] (K : V → V → ℝ) (u v : V) : ℝ :=
  (1 / 2 : ℝ) * (if u = v then 1 else 0) + (1 / 2 : ℝ) * K u v

/-- Sequential composition of lazy transitions from a list of kernels. -/
noncomputable def composeLazy {V : Type*} [Fintype V] [DecidableEq V] :
    List (V → V → ℝ) → (V → V → ℝ)
  | [] => fun u v => if u = v then 1 else 0
  | K :: Ks => matMul (lazyKernel K) (composeLazy Ks)

/-- The composite transition `J_{k,n}` applying lazy versions of `K_0, ..., K_{k-1}` in order. -/
noncomputable def treeJ {d n : ℕ} (k : ℕ) (K : Fin k → TreeSheet d n → TreeSheet d n → ℝ) :
    TreeSheet d n → TreeSheet d n → ℝ :=
  composeLazy (List.ofFn K)

/-- Expected absolute discrepancy `E_K |φ(u) - φ(v)|` under uniform input `u`. -/
noncomputable def expectedDiscrepancy {V : Type*} [Fintype V] (K : V → V → ℝ) (φ : V → ℝ) : ℝ :=
  (∑ u, ∑ v, K u v * |φ u - φ v|) / (Fintype.card V : ℝ)

/-- An inverse tower of finite transitive monodromy group actions `(G_n, T_n)`. -/
structure MonodromyTower where
  G : ℕ → Type
  instGroup : ∀ n, Group (G n)
  instFintypeG : ∀ n, Fintype (G n)
  T : ℕ → Type
  instFintypeT : ∀ n, Fintype (T n)
  instNonemptyT : ∀ n, Nonempty (T n)
  instAction : ∀ n, MulAction (G n) (T n)
  transitive : ∀ n (x y : T n), ∃ g : G n, g • x = y
  projG : ∀ n, G (n + 1) →* G n
  projG_surj : ∀ n, Function.Surjective (projG n)
  projT : ∀ n, T (n + 1) → T n
  projT_surj : ∀ n, Function.Surjective (projT n)
  equivariant : ∀ n (g : G (n + 1)) (x : T (n + 1)),
    projT n (g • x) = projG n g • projT n x

attribute [instance] MonodromyTower.instGroup MonodromyTower.instFintypeG
  MonodromyTower.instFintypeT MonodromyTower.instNonemptyT MonodromyTower.instAction

/-- Iterated group projection `G_{k + m} →* G_k`. -/
def MonodromyTower.projGStep (MT : MonodromyTower) (k : ℕ) :
    (m : ℕ) → MT.G (k + m) →* MT.G k
  | 0 => MonoidHom.id (MT.G k)
  | m + 1 => (MT.projGStep k m).comp (MT.projG (k + m))

/-- Iterated sheet projection `T_{k + m} → T_k`. -/
def MonodromyTower.projTStep (MT : MonodromyTower) (k : ℕ) :
    (m : ℕ) → MT.T (k + m) → MT.T k
  | 0, x => x
  | m + 1, x => MT.projTStep k m (MT.projT (k + m) x)

/-- Normal kernel `N_{k+m, k} = ker(G_{k+m} → G_k)`. -/
def MonodromyTower.kernelSubgroup (MT : MonodromyTower) (k m : ℕ) :
    Subgroup (MT.G (k + m)) :=
  (MT.projGStep k m).ker

/-! ### Sections 5–6: Orbifold Weights, Euler Characteristic, and Graph Components -/

/-- Orbifold point weight in `ℕ ∪ {∞}` (valid weights satisfy `n ≥ 1` or `∞`, with `1/∞ = 0`). -/
inductive OrbWeight where
  | fin (n : ℕ)
  | infty
  deriving DecidableEq

/-- A valid orbifold weight is a positive integer `≥ 1` or `∞`. -/
def OrbWeight.IsValid : OrbWeight → Prop
  | .fin n => 1 ≤ n
  | .infty => True

/-- A marked (nontrivial) orbifold weight is an integer `≥ 2` or `∞`. -/
def OrbWeight.IsMarked : OrbWeight → Prop
  | .fin n => 2 ≤ n
  | .infty => True

/-- Reciprocal `1 / m` in `ℚ`, with `1 / ∞ = 0`. -/
def OrbWeight.invQ : OrbWeight → ℚ
  | .fin n => if n = 0 then 0 else (1 : ℚ) / (n : ℚ)
  | .infty => 0

/-- Ratio `e / m` in `ℚ`, with `e / ∞ = 0`. -/
def OrbWeight.divQ (e : ℕ) : OrbWeight → ℚ
  | .fin n => if n = 0 then 0 else (e : ℚ) / (n : ℚ)
  | .infty => 0

/-- Comparison `e ≤ m` allowing `m = ∞`. -/
def OrbWeight.geNat (e : ℕ) : OrbWeight → Prop
  | .fin n => e ≤ n
  | .infty => True

/-- Orbifold Euler characteristic `χ = 2 - ∑ (1 - 1/m)` on `ℙ¹`. -/
def orbEuler (W : Multiset OrbWeight) : ℚ :=
  2 - (W.map (fun w => (1 : ℚ) - w.invQ)).sum

/-- The four classical parabolic finite orbifold signatures on `ℙ¹` with `χ = 0`. -/
def IsParabolicFiniteSignature (W : Multiset OrbWeight) : Prop :=
  W = {OrbWeight.fin 2, OrbWeight.fin 2, OrbWeight.fin 2, OrbWeight.fin 2} ∨
  W = {OrbWeight.fin 2, OrbWeight.fin 3, OrbWeight.fin 6} ∨
  W = {OrbWeight.fin 2, OrbWeight.fin 4, OrbWeight.fin 4} ∨
  W = {OrbWeight.fin 3, OrbWeight.fin 3, OrbWeight.fin 3}

/-- Undirected connected-component equivalence relation generated by `adj`. -/
def SameComponent {V : Type*} (adj : V → V → Prop) : V → V → Prop :=
  Relation.EqvGen adj

/-! ### Sections 8–9: Comparable Degrees, Translated Subgroup Sets, and Progressions -/

/-- Degree comparability `max_i d_i^{n_i} / min_i d_i^{n_i} ≤ c` expressed without division. -/
def IsComparableTuple {r : ℕ} (d : Fin r → ℕ) (c : ℝ) (n : Fin r → ℕ) : Prop :=
  ∀ i j : Fin r, ((d i : ℝ) ^ (n i)) ≤ c * ((d j : ℝ) ^ (n j))

/-- A single translated subgroup intersection `u + (H ∩ ℕ^r)` inside `ℕ^r`. -/
def BasicHitSet {r : ℕ} (u : Fin r → ℕ) (H : AddSubgroup (Fin r → ℤ)) :
    Set (Fin r → ℕ) :=
  {n | ∃ v : Fin r → ℕ, (fun i => (v i : ℤ)) ∈ H ∧ ∀ i, n i = u i + v i}

/-- A finite union of translated subgroup intersections `u + (H ∩ ℕ^r)` in `ℕ^r`. -/
def IsFiniteUnionBasicHitSets {r : ℕ} (S : Set (Fin r → ℕ)) : Prop :=
  ∃ (I : Finset ℕ) (u : ℕ → Fin r → ℕ) (H : ℕ → AddSubgroup (Fin r → ℤ)),
    S = ⋃ k ∈ I, BasicHitSet (u k) (H k)

/-- An arithmetic progression `{a + k * b : k ∈ ℕ}` in `ℕ`. -/
def ArithProg (a b : ℕ) : Set ℕ :=
  {n | ∃ k : ℕ, n = a + k * b}

/-- A finite union of positive-step arithmetic progressions and a finite set in `ℕ`. -/
def IsFiniteUnionArithProgAndFinite (S : Set ℕ) : Prop :=
  ∃ (F : Finset ℕ) (I : Finset ℕ) (a b : ℕ → ℕ),
    (∀ k ∈ I, 0 < b k) ∧ S = (F : Set ℕ) ∪ ⋃ k ∈ I, ArithProg (a k) (b k)

/-- Canonical height limit property `|h₁(f(z)) - d · h₁(z)| ≤ C`. -/
def HasHeightScaling {X : Type*} (f : X → X) (h₁ : X → ℝ) (d : ℕ) (C : ℝ) : Prop :=
  ∀ z : X, |h₁ (f z) - (d : ℝ) * h₁ z| ≤ C

/-- Northcott finiteness on the forward orbit of `z`: bounded height implies finite subset. -/
def HasOrbitNorthcott {X : Type*} (f : X → X) (h₁ : X → ℝ) (z : X) : Prop :=
  ∀ B : ℝ, Set.Finite {y : X | (∃ n : ℕ, f^[n] z = y) ∧ h₁ y ≤ B}

/-! ### Section 10: Semigroups of Self-Maps, Invariant Means, and Common Iterates -/

/-- Two self-maps `A, B` have a common positive iterate `A^k = B^l` (`k, l > 0`). -/
def HasCommonIterate {X : Type*} (A B : X → X) : Prop :=
  ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ A^[k] = B^[l]

/-- A subsemigroup of self-maps on `X` under composition. -/
structure MapSemigroup (X : Type*) where
  carrier : Set (X → X)
  comp_mem : ∀ {f g}, f ∈ carrier → g ∈ carrier → f ∘ g ∈ carrier

/-- A finitely additive probability measure on all subsets of a type `α`. -/
structure FinitelyAdditiveProb (α : Type*) where
  μ : Set α → ℝ
  nonneg : ∀ E, 0 ≤ μ E
  univ_eq_one : μ Set.univ = 1
  empty_eq_zero : μ ∅ = 0
  add_disjoint : ∀ E F, Disjoint E F → μ (E ∪ F) = μ E + μ F

/-- Left invariance of a finitely additive probability mean on a map semigroup. -/
def IsLeftInvariantMean {X : Type*} (S : MapSemigroup X)
    (m : FinitelyAdditiveProb S.carrier) : Prop :=
  ∀ (A : S.carrier) (E : Set S.carrier),
    m.μ {B | (⟨A.1 ∘ B.1, S.comp_mem A.2 B.2⟩ : S.carrier) ∈ E} = m.μ E

/-- Right invariance of a finitely additive probability mean on a map semigroup. -/
def IsRightInvariantMean {X : Type*} (S : MapSemigroup X)
    (m : FinitelyAdditiveProb S.carrier) : Prop :=
  ∀ (A : S.carrier) (E : Set S.carrier),
    m.μ {B | (⟨B.1 ∘ A.1, S.comp_mem B.2 A.2⟩ : S.carrier) ∈ E} = m.μ E

/-- Two-sided invariance of a finitely additive probability mean on a map semigroup. -/
def IsTwoSidedInvariantMean {X : Type*} (S : MapSemigroup X)
    (m : FinitelyAdditiveProb S.carrier) : Prop :=
  IsLeftInvariantMean S m ∧ IsRightInvariantMean S m

/-- Left reversibility of a map semigroup: `A S ∩ B S ≠ ∅` for all `A, B ∈ S`. -/
def IsLeftReversible {X : Type*} (S : MapSemigroup X) : Prop :=
  ∀ A ∈ S.carrier, ∀ B ∈ S.carrier,
    ∃ X₁ ∈ S.carrier, ∃ Y₁ ∈ S.carrier, A ∘ X₁ = B ∘ Y₁

/-- Containment of a semigroup in the union of centralizers of positive iterates of `P`. -/
def InCentralizerUnion {X : Type*} (S : MapSemigroup X) (P : X → X) : Prop :=
  ∀ A ∈ S.carrier, ∃ m : ℕ, 0 < m ∧ A ∘ P^[m] = P^[m] ∘ A

/-! ### Part 3: Explicit Typed Interfaces for Main Theorem Assemblies (Theorems D, B, A, C) -/

/-- Abstract space of complex rational maps on `ℙ¹` with composition, iteration, degree,
and the predicate `isSpecial` (Lattès, or Möbius-conjugate to `z^{±d}` or `±T_d`). -/
structure RationalMapSpace where
  Pt : Type
  Map : Type
  eval : Map → Pt → Pt
  comp : Map → Map → Map
  iter : Map → ℕ → Map
  deg : Map → ℕ
  isSpecial : Map → Prop
  eval_comp : ∀ f g x, eval (comp f g) x = eval f (eval g x)
  deg_comp : ∀ f g, deg (comp f g) = deg f * deg g
  eval_iter : ∀ f n x, eval (iter f n) x = (eval f)^[n] x
  deg_iter : ∀ f n, deg (iter f n) = (deg f) ^ n
  eval_ext : ∀ f g, (∀ x, eval f x = eval g x) → f = g

/-- Coordinatewise multi-time iterate `F_n(a) = (f_1^{n_1}(a_1), ..., f_r^{n_r}(a_r))`. -/
def evalMulti (R : RationalMapSpace) {r : ℕ}
    (f : Fin r → R.Map) (n : Fin r → ℕ) (a : Fin r → R.Pt) : Fin r → R.Pt :=
  fun i => R.eval (R.iter (f i) (n i)) (a i)

/-- Explicit interface for Theorem D (Sections 2–6): encapsulates the projective system of
new self-fibre-product components `f^n(x) = f^n(y)` (`f^{n-1}(x) ≠ f^{n-1}(y)` generically),
the monodromy/orbifold realization of a persistent low-genus sequence (Sections 2–5),
the Lüroth block factorization (Section 5.2), and Milnor's parabolic orbifold theorem
`[Mi, Theorem 4.1, equation (7)]` for Lattès maps. -/
structure TheoremDInterface (R : RationalMapSpace) where
  /-- Projective system of new components at depth `n + 1` (so index `0` is depth `1`). -/
  selfSys : R.Map → ProjectiveSystem
  compGenus : ∀ (f : R.Map) (j : ℕ), (selfSys f).F j → ℕ
  compProjDeg : ∀ (f : R.Map) (j : ℕ), (selfSys f).F j → ℕ
  compProjDeg_pos : ∀ (f : R.Map) (j : ℕ) (C : (selfSys f).F j), 1 ≤ compProjDeg f j C
  compProjDeg_le : ∀ (f : R.Map) (j : ℕ) (C : (selfSys f).F j),
    compProjDeg f j C ≤ (R.deg f) ^ (j + 1)
  /-- Riemann–Hurwitz compatibility under `(f^{n-j}, f^{n-j})` (Lemma 2.1). -/
  proj_compat : ∀ (f : R.Map) (j k : ℕ) (C : (selfSys f).F (j + k)),
    ∃ s : ℕ, 1 ≤ s ∧
      s * compProjDeg f j ((selfSys f).projStep j k C) =
        (R.deg f) ^ k * compProjDeg f (j + k) C ∧
      (s : ℤ) * (2 * (compGenus f j ((selfSys f).projStep j k C) : ℤ) - 2) ≤
        2 * (compGenus f (j + k) C : ℤ) - 2
  /-- Monodromy + orbifold alternative arising from a persistent genus-`≤ 1` family
  (Sections 2.2–6): either a non-exceptional periodic critical point yields a block
  factorization sequence violating the Hurwitz `-1/42` gap (Eq. (13)), or `S` consists
  of at most two exceptional points with `χ = 0` yielding (i) two exceptional points
  (conjugate to `c z^{±d}`), (ii) one exceptional point (conjugate to a polynomial
  `p ∈ ℂ[X]` satisfying `p(X)^2 - 1 = (X^2 - 1) q(X)^2`), or (iii) zero exceptional
  points (parabolic orbifold on `ℙ¹` with `χ = 0`, Lattès by `[Mi, Thm 4.1, eq. (7)]`). -/
  persistent_dichotomy : ∀ (f : R.Map), 2 ≤ R.deg f →
    (∃ seq : ∀ j : ℕ, (selfSys f).F j,
      (∀ j, (selfSys f).proj j (seq (j + 1)) = seq j) ∧
      (∀ j, compGenus f j (seq j) ≤ 1)) →
    (∃ C_Δ : ℚ, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∃ (D : ℕ) (W : Multiset OrbWeight) (Δ : ℚ),
        2 ^ n ≤ D ∧
        (∀ w ∈ W, w.IsMarked) ∧
        3 ≤ Δ ∧ Δ ≤ C_Δ ∧
        (2 : ℚ) = (D : ℚ) * orbEuler W + Δ) ∨
    (∃ c : ℂ, c ≠ 0 ∧
      ((∃ l : ℂ, l ≠ 0 ∧ ∀ z : ℂ, l⁻¹ * (c * (l * z) ^ (R.deg f)) = z ^ (R.deg f)) ∧
       (∃ l : ℂ, l ≠ 0 ∧ ∀ z : ℂ, z ≠ 0 →
         l⁻¹ * (c * (l * z)⁻¹ ^ (R.deg f)) = z⁻¹ ^ (R.deg f)) →
        R.isSpecial f)) ∨
    (∃ (p q : Polynomial ℂ), p.natDegree = R.deg f ∧
      p ^ 2 - 1 = (Polynomial.X ^ 2 - 1) * q ^ 2 ∧
      ((p = Polynomial.Chebyshev.T ℂ (R.deg f) ∨
        p = -Polynomial.Chebyshev.T ℂ (R.deg f)) → R.isSpecial f)) ∨
    (∃ W : Multiset OrbWeight, (∀ w ∈ W, w.IsMarked) ∧ orbEuler W = 0 ∧
      (IsParabolicFiniteSignature W → R.isSpecial f) ∧
      (∀ w ∈ W, w ≠ OrbWeight.infty))

/-- Explicit interface for Theorem B (Sections 7–8): connects curves in `(ℙ¹)^r`, their
inverse components under `F_n`, Section 7 fibre-square ramification data, Moriwaki heights
and Northcott finiteness `[Mo, §§3–4]`, and Section 8.3 pair-projection fibre products. -/
structure TheoremBInterface (R : RationalMapSpace) extends TheoremDInterface R where
  Curve : ℕ → Type
  curvePoints : ∀ {r : ℕ}, Curve r → Set (Fin r → R.Pt)
  dominatesAll : ∀ {r : ℕ}, Curve r → Prop
  curveGenus : ∀ {r : ℕ}, Curve r → ℕ
  /-- The set of irreducible components of `F_n^{-1}(C)`. -/
  invComp : ∀ {r : ℕ}, (Fin r → R.Map) → (Fin r → ℕ) → Curve r → Set (Curve r)
  /-- `F_t(C) = C` for a tuple `t` of positive times. -/
  isPeriodic : ∀ {r : ℕ}, (Fin r → R.Map) → (Fin r → ℕ) → Curve r → Prop
  /-- If two tuples `n₁ < n₂` share the exact same inverse component `Y`, the difference
  `t = n₂ - n₁` satisfies `F_t(C) = C` (Section 8.3). -/
  same_invComp_implies_periodic : ∀ {r : ℕ} (f : Fin r → R.Map) (C Y : Curve r)
    (n₁ n₂ : Fin r → ℕ),
    (∀ i, n₁ i < n₂ i) →
    Y ∈ invComp f n₁ C → Y ∈ invComp f n₂ C →
    isPeriodic f (fun i => n₂ i - n₁ i) C
  /-- Converse periodicity properties: `F_t(C) = C` forces equal iterate degrees `d_i^{t_i}`
  and makes `C` an inverse component of `F_{m · t}^{-1}(C)` for every `m ≥ 1` (Section 8.3). -/
  periodic_deg_equal : ∀ {r : ℕ} (f : Fin r → R.Map) (t : Fin r → ℕ) (C : Curve r),
    dominatesAll C → (∀ i, 0 < t i) → isPeriodic f t C →
    ∀ i j, (R.deg (f i)) ^ (t i) = (R.deg (f j)) ^ (t j)
  periodic_self_invComp : ∀ {r : ℕ} (f : Fin r → R.Map) (t : Fin r → ℕ) (C : Curve r),
    (∀ i, 0 < t i) → isPeriodic f t C →
    ∀ m : ℕ, 0 < m → C ∈ invComp f (fun i => m * t i) C
  /-- Periodicity preserves membership in `C` under forward shift by `t`. -/
  periodic_forward_mem : ∀ {r : ℕ} (f : Fin r → R.Map) (t : Fin r → ℕ) (C : Curve r),
    isPeriodic f t C →
    ∀ x : Fin r → R.Pt, x ∈ curvePoints C → evalMulti R f t x ∈ curvePoints C
  /-- Section 7 total projection degrees `a, b` of the union of genus-`≤ h` inverse components
  in dimension two (`r = 2`). -/
  degSum1 : (Fin 2 → R.Map) → (Fin 2 → ℕ) → Curve 2 → ℕ → ℕ
  degSum2 : (Fin 2 → R.Map) → (Fin 2 → ℕ) → Curve 2 → ℕ → ℕ
  /-- Section 7 fibre-square ramification inequalities feeding into `sec_7_fibre_square_degree_sum_bound`.
  Holds unconditionally for all comparable tuples `n` (including empty `X` with `l = 0`). -/
  fibre_square_data : ∀ (f : Fin 2 → R.Map) (C : Curve 2) (c : ℝ) (h : ℕ),
    2 ≤ R.deg (f 0) → 2 ≤ R.deg (f 1) → dominatesAll C → 1 ≤ c →
    ∃ (p q : ℕ) (C₀ : ℝ), 1 ≤ p ∧ 1 ≤ q ∧ 0 ≤ C₀ ∧
      ∀ (n : Fin 2 → ℕ),
        IsComparableTuple (fun i => R.deg (f i)) c n →
        ∀ (k : ℕ) (M : ℝ), 0 ≤ M →
          (∀ m ≥ k, ∀ comp : (selfSys (f 0)).F m,
            M * (compProjDeg (f 0) m comp : ℝ) ≤
              (2 * (compGenus (f 0) m comp : ℤ) - 2 : ℤ)) →
          ∃ l : ℕ,
            ((R.deg (f 0)) ^ (n 0)) * degSum1 f n C h = p * l ∧
            ((R.deg (f 1)) ^ (n 1)) * degSum2 f n C h = q * l ∧
            M * ((degSum1 f n C h : ℝ) * (degSum2 f n C h : ℝ) / (q : ℝ) -
                 (degSum1 f n C h : ℝ) * ((R.deg (f 0) : ℝ) ^ k)) ≤
              C₀ * (degSum1 f n C h : ℝ) * (degSum2 f n C h : ℝ)
  /-- Coordinate transposition of a curve in `(ℙ¹)^2` (Section 7 symmetry between `f 0` and `f 1`). -/
  swapCurve : Curve 2 → Curve 2
  swapCurve_dominates : ∀ C : Curve 2, dominatesAll C → dominatesAll (swapCurve C)
  swapCurve_degSum : ∀ (f : Fin 2 → R.Map) (C : Curve 2) (h : ℕ) (n : Fin 2 → ℕ),
    degSum1 (fun i => f (1 - i)) (fun i => n (1 - i)) (swapCurve C) h = degSum2 f n C h ∧
    degSum2 (fun i => f (1 - i)) (fun i => n (1 - i)) (swapCurve C) h = degSum1 f n C h
  /-- Section 8.2 Moriwaki height + Northcott + Bézout test-point separation (`[Mo, §§3–4]`):
  a uniform degree-sum bound `B₀` produces `N > 2 B₀^2` test points with finite fibre sets
  separating any two distinct bounded-genus inverse curves. -/
  bezout_test_points : ∀ (f : Fin 2 → R.Map) (C : Curve 2) (c : ℝ) (h B₀ : ℕ),
    2 ≤ R.deg (f 0) → 2 ≤ R.deg (f 1) → dominatesAll C → 1 ≤ c →
    (∀ n : Fin 2 → ℕ, IsComparableTuple (fun i => R.deg (f i)) c n →
      degSum1 f n C h ≤ B₀ ∧ degSum2 f n C h ≤ B₀) →
    ∃ (N : ℕ) (W : Fin N → Finset R.Pt)
      (chooseVal : Curve 2 → ∀ j : Fin N, {w : R.Pt // w ∈ W j}),
      2 * B₀ ^ 2 < N ∧
      ∀ (Y₁ Y₂ : Curve 2),
        (∃ n₁, IsComparableTuple (fun i => R.deg (f i)) c n₁ ∧
          Y₁ ∈ invComp f n₁ C ∧ curveGenus Y₁ ≤ h) →
        (∃ n₂, IsComparableTuple (fun i => R.deg (f i)) c n₂ ∧
          Y₂ ∈ invComp f n₂ C ∧ curveGenus Y₂ ≤ h) →
        Y₁ ≠ Y₂ →
        Nat.card {j : Fin N // chooseVal Y₁ j = chooseVal Y₂ j} ≤ 2 * B₀ ^ 2
  /-- Section 8.3 projection of a dominant curve `C ⊆ (ℙ¹)^r` onto coordinate pair `(i₀, j)`. -/
  pairProj : ∀ {r : ℕ}, Curve r → (i₀ j : Fin r) → i₀ ≠ j → Curve 2
  pairProj_dominates : ∀ {r : ℕ} (C : Curve r) (i₀ j : Fin r) (hij : i₀ ≠ j),
    dominatesAll C → dominatesAll (pairProj C i₀ j hij)
  /-- Section 8.3 projection from `r ≥ 2` to pairs `(i₀, j)` and finite fibre product reconstruction. -/
  pair_projection_finiteness : ∀ {r : ℕ} (f : Fin r → R.Map) (C : Curve r)
    (c : ℝ) (h : ℕ) (i₀ : Fin r),
    2 ≤ r → (∀ i, 2 ≤ R.deg (f i)) → dominatesAll C → 1 ≤ c →
    (∀ (j : Fin r) (hij : i₀ ≠ j),
      Set.Finite {Yij : Curve 2 |
        ∃ n : Fin 2 → ℕ,
          IsComparableTuple (fun k => R.deg (if k = 0 then f i₀ else f j)) c n ∧
          Yij ∈ invComp (fun k => if k = 0 then f i₀ else f j) n (pairProj C i₀ j hij) ∧
          curveGenus Yij ≤ h}) →
    Set.Finite {Y : Curve r |
      ∃ n : Fin r → ℕ,
        IsComparableTuple (fun i => R.deg (f i)) c n ∧
        Y ∈ invComp f n C ∧ curveGenus Y ≤ h}

/-- Explicit interface for Theorem A (Section 9): Moriwaki height `[Mo, §§3–4]` (scoped
to the finitely generated field of definition of each fixed tuple `(f, C, a)`), Faltings'
genus bound `[Fa, Ch. VI, Thm 3]`, Ghioca–Tucker–Zieve semiabelian theorem
`[GTZ11, Thm 1.3(a)]`, and Cassels' `p`-adic linear progression theorem `[Ca]`. -/
structure TheoremAInterface (R : RationalMapSpace) extends TheoremBInterface R where
  /-- Moriwaki height `h₁` over the finitely generated field of definition of `(f, C, a)`
  (`[Mo, §§3–4]`), satisfying lower boundedness, Equation (16) scaling for every `f_i`,
  Northcott finiteness along each forward orbit `a_i`, and projection height comparison
  on the dominant curve `C` (Section 8.1). -/
  moriwaki_height : ∀ {r : ℕ} (f : Fin r → R.Map) (C : Curve r) (a : Fin r → R.Pt),
    dominatesAll C → (∀ i, 1 ≤ R.deg (f i)) →
    ∃ (h₁ : R.Pt → ℝ) (B α β : ℝ),
      0 < α ∧ 0 ≤ β ∧
      (∀ x : R.Pt, B ≤ h₁ x) ∧
      (∀ i : Fin r, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧ HasHeightScaling (R.eval (f i)) h₁ (R.deg (f i)) Cᵢ) ∧
      (∀ i : Fin r, HasOrbitNorthcott (R.eval (f i)) h₁ (a i)) ∧
      (∀ x ∈ curvePoints C, ∀ i j : Fin r, h₁ (x i) ≤ α * h₁ (x j) + β)
  /-- Faltings' genus bound `[Fa, Ch. VI, Thm 3]` applied to shifted inverse curves in
  Section 9.1: if `S = {n : F_n(a) ∈ C}` has every coordinate unbounded along some infinite
  subset, then for every `m`, `F_m^{-1}(C)` has an irreducible component of genus `≤ 1`. -/
  faltings_low_genus : ∀ {r : ℕ} (f : Fin r → R.Map) (C : Curve r) (a : Fin r → R.Pt),
    2 ≤ r → (∀ i, 2 ≤ R.deg (f i)) → dominatesAll C →
    (∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y}) →
    (∀ B : ℕ, ∃ n : Fin r → ℕ, (∀ i, B ≤ n i) ∧ evalMulti R f n a ∈ curvePoints C) →
    ∀ m : Fin r → ℕ, ∃ Y ∈ invComp f m C, curveGenus Y ≤ 1
  /-- Section 9.2 all-special case via algebraic-group lift and `[GTZ11, Theorem 1.3(a)]`. -/
  special_factors_dml : ∀ {r : ℕ} (f : Fin r → R.Map) (C : Curve r) (a : Fin r → R.Pt),
    2 ≤ r → (∀ i, 2 ≤ R.deg (f i)) → (∀ i, R.isSpecial (f i)) →
    dominatesAll C →
    (∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y}) →
    IsFiniteUnionBasicHitSets {n : Fin r → ℕ | evalMulti R f n a ∈ curvePoints C}
  /-- Section 9.3 all-linear (`deg = 1`) single-time case via Cassels' embedding `[Ca]` and
  `p`-adic Mahler/Skolem interpolation. -/
  all_linear_single_time : ∀ {r : ℕ} (f : Fin r → R.Map) (C : Curve r) (a : Fin r → R.Pt),
    (∀ i, R.deg (f i) = 1) →
    IsFiniteUnionArithProgAndFinite
      {n : ℕ | evalMulti R f (fun _ => n) a ∈ curvePoints C}

/-- Explicit interface for Theorem C (Section 10): diagonal curve in `(ℙ¹)^2`, Pakovich's
special-map orbit intersection theorem `[P23, Theorem 1.6]`, rational-parametrization
component extraction, and Pakovich's centralizer/amenability theorems `[P22, Thms 2.15, 2.19]`. -/
structure TheoremCInterface (R : RationalMapSpace) extends TheoremAInterface R where
  diagCurve : Curve 2
  diagCurve_dominates : dominatesAll diagCurve
  diagCurve_points : ∀ x : Fin 2 → R.Pt, x ∈ curvePoints diagCurve ↔ x 0 = x 1
  diagCurve_periodic_iff : ∀ (A B : R.Map) (k l : ℕ), 0 < k → 0 < l →
    (isPeriodic (fun i => if i = 0 then A else B) (fun i => if i = 0 then k else l) diagCurve ↔
      R.iter A k = R.iter B l)
  /-- If `A^n ∘ X = B^m ∘ Y`, the image of `ℙ¹` under `(X, Y)` is a genus-`0` component of
  `A^n(x) = B^m(y)` (Section 10). -/
  semiconj_gives_rational_comp : ∀ (A B X Y : R.Map) (n m : ℕ),
    0 < n → 0 < m →
    R.comp (R.iter A n) X = R.comp (R.iter B m) Y →
    ∃ C ∈ invComp (fun i => if i = 0 then A else B) (fun i => if i = 0 then n else m) diagCurve,
      curveGenus C = 0
  /-- Pakovich `[P23, Theorem 1.6]`: two special maps whose forward orbits have infinite
  intersection share a common iterate. -/
  pakovich_P23_thm_1_6 : ∀ (A B : R.Map) (x₀ y₀ : R.Pt),
    2 ≤ R.deg A → 2 ≤ R.deg B → R.isSpecial A → R.isSpecial B →
    Set.Infinite ({z : R.Pt | ∃ n : ℕ, (R.eval A)^[n] x₀ = z} ∩
                  {z : R.Pt | ∃ m : ℕ, (R.eval B)^[m] y₀ = z}) →
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ R.iter A k = R.iter B l
  /-- Pakovich `[P22, Theorems 2.15 and 2.19]`: a nonempty semigroup of nonlinear rational maps
  contained in the union of centralizers of positive iterates of a nonspecial map `P`
  has pairwise common iterates and admits a two-sided invariant mean. -/
  pakovich_P22_thms_2_15_2_19 : ∀ (S : MapSemigroup R.Pt) (P : R.Map),
    S.carrier.Nonempty →
    (∀ g ∈ S.carrier, ∃ f : R.Map, 2 ≤ R.deg f ∧ R.eval f = g) →
    2 ≤ R.deg P → ¬ R.isSpecial P →
    InCentralizerUnion S (R.eval P) →
    (∀ A ∈ S.carrier, ∀ B ∈ S.carrier, HasCommonIterate A B) ∧
    (∃ m : FinitelyAdditiveProb S.carrier, IsTwoSidedInvariantMean S m)

end CurveDML
