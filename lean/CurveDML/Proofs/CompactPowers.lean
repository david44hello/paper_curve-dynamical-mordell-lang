-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
public import CurveDML.Proofs.AnalyticTimes
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity

/-! # Zeros on compact p-adic power orbits

A positive power enters a neighborhood of one on which the exponential
is locally invertible. Interpolating its powers on the p-adic integers
turns the original zero test into finitely many analytic tests. No
commutativity of the ambient complete normed algebra is required.
-/

namespace CurveDML
open Filter Metric Topology NormedSpace
open scoped NNReal ENNReal

variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

/-- The elementary bound on the valuation of a factorial gives a positive
radius even without normalizing the norm of the identity. -/
private theorem positive_radius (p : ℕ) [Fact p.Prime] (A : Type*) [NormedRing A]
    [NormedAlgebra ℚ_[p] A] : 0 < (expSeries ℚ_[p] A).radius := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p from (Fact.out : p.Prime).pos)
  have hp : (0 : ℝ) < p := zero_lt_one.trans_le hp1
  let r : ℝ≥0 := ⟨(p : ℝ)⁻¹, (inv_pos.mpr hp).le⟩
  have hpos : 0 < (r : ℝ≥0∞) := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (inv_pos.mpr hp))
  refine lt_of_lt_of_le hpos ((expSeries ℚ_[p] A).le_radius_of_eventually_le 1 ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hfac : ‖(n.factorial : ℚ_[p])⁻¹‖ ≤ (p : ℝ)^n := by
    rw [norm_inv, Padic.norm_eq_zpow_neg_valuation
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), Padic.valuation_natCast,
      zpow_neg,inv_inv,zpow_natCast]
    exact pow_le_pow_right₀ hp1 (padicValNat_factorial_le p n)
  rw [expSeries_eq_ofScalars]
  have hle := FormalMultilinearSeries.ofScalars_norm_le A
    (fun k => (k.factorial : ℚ_[p])⁻¹) n hn
  refine (mul_le_mul_of_nonneg_right (hle.trans hfac) (by positivity : 0 ≤ (r : ℝ)^n)).trans ?_
  change (p : ℝ)^n * ((p : ℝ)⁻¹)^n ≤ 1
  rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow]

/-- Consecutive terms of a convergent subsequence give positive powers
converging to one. -/
private theorem power_near_one (T : Aˣ) (K : Set Aˣ) (hc : IsCompact K)
    (hk : ∀ n : ℕ, T^n ∈ K) {V : Set A} (hv : V ∈ 𝓝 (1 : A)) :
    ∃ q : ℕ, 0 < q ∧ (T : A)^q ∈ V := by
  let _ : FirstCountableTopology Aˣ := Units.isEmbedding_embedProduct.firstCountableTopology
  obtain ⟨a,_,φ,hφ,ht⟩ := hc.tendsto_subseq (x := fun n : ℕ => T^n) hk
  have ht' : Tendsto (fun n => T ^ φ (n+1) * (T ^ φ n)⁻¹) atTop (𝓝 (1 : Aˣ)) := by
    simpa only [Function.comp_def,mul_inv_cancel] using
      (ht.comp (tendsto_add_atTop_nat 1)).mul ht.inv
  have hu := (Units.continuous_val.tendsto (1 : Aˣ)).comp ht'
  obtain ⟨n,hn⟩ := (hu.eventually (eventually_mem_set.mpr hv)).exists
  have hlt := hφ (Nat.lt_succ_self n)
  refine ⟨φ (n+1) - φ n, Nat.sub_pos_of_lt hlt, ?_⟩
  rw [← Units.val_pow_eq_pow_val, pow_sub T hlt.le]
  exact hn

variable [CompleteSpace A]

private theorem exp_power (T : Aˣ) (K : Set Aˣ) (hc : IsCompact K) (hk : ∀ n : ℕ, T^n ∈ K)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A] :
    ∃ (q : ℕ) (L : A), 0 < q ∧ L ∈ eball 0 (expSeries ℚ_[p] A).radius ∧
      exp L = (T : A)^q := by
  have hpos := positive_radius p A
  have hd : HasStrictFDerivAt exp
      ((ContinuousLinearEquiv.refl ℚ_[p] A) : A →L[ℚ_[p]] A) 0 :=
    hasStrictFDerivAt_exp_zero_of_radius_pos hpos
  have hmap := hd.map_nhds_eq_of_equiv
  rw [exp_zero] at hmap
  have hv : exp '' eball (0 : A) (expSeries ℚ_[p] A).radius ∈ 𝓝 (1 : A) := by
    rw [← hmap]
    exact image_mem_map (eball_mem_nhds _ hpos)
  obtain ⟨q,hq,L,hl,he⟩ := power_near_one T K hc hk hv
  exact ⟨q,L,hq,hl,he⟩

omit [CompleteSpace A] in
private theorem scalar_ball {L : A} (hl : L ∈ eball 0 (expSeries ℚ_[p] A).radius)
    (z : ℚ_[p]) (hz : ‖z‖ ≤ 1) : z • L ∈ eball 0 (expSeries ℚ_[p] A).radius := by
  rw [mem_eball,edist_dist,dist_zero_right] at hl ⊢
  apply lt_of_le_of_lt _ hl
  apply ENNReal.ofReal_le_ofReal
  exact (norm_smul_le z L).trans (mul_le_of_le_one_left (norm_nonneg _) hz)

private theorem exp_multiples {L : A} (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] A]
    (hl : L ∈ eball 0 (expSeries ℚ_[p] A).radius) (j : ℕ) :
    exp ((j : ℚ_[p]) • L) = exp L ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : ‖(j : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (j : ℤ)
    rw [Nat.cast_succ, add_smul, one_smul, exp_add_of_commute_of_mem_ball
      ((Commute.refl L).smul_left _) (scalar_ball hl _ hj) hl, ih, pow_succ]

/-- Simultaneous linear tests on powers of an invertible operator with
relatively compact powers have a finite progression description. -/
public theorem arithmetic_of_compact_powers {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℚ_[p] E] (T : Aˣ) (K : Set Aˣ) (hc : IsCompact K)
    (hk : ∀ n : ℕ, T^n ∈ K) (test : A →L[ℚ_[p]] E) :
    IsFiniteUnionArithProgAndFinite {n : ℕ | test ((T : A)^n) = 0} := by
  obtain ⟨q,L,hq,hl,he⟩ := exp_power T K hc hk p
  let F (b : Fin q) (z : ℚ_[p]) := test ((T : A)^b.val * exp (z • L))
  apply arithmetic_of_analytic_interpolation _ q hq F
  · intro b z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have hlin : AnalyticAt ℚ_[p] (fun y : ℚ_[p] => y • L) z :=
      analyticAt_id.smul analyticAt_const
    have hexp : AnalyticAt ℚ_[p] (fun y : ℚ_[p] => exp (y • L)) z :=
      (analyticAt_exp_of_mem_ball _ (scalar_ball hl z hz)).comp (f := fun y : ℚ_[p] => y • L) hlin
    have hprod : AnalyticAt ℚ_[p] (fun y : ℚ_[p] => (T : A)^b.val * exp (y • L)) z :=
      analyticAt_const.mul hexp
    exact (test.analyticAt _).comp hprod
  · intro b j
    simp only [Set.mem_ofPred_eq, F, exp_multiples p hl, he, pow_add, pow_mul]

end CurveDML
