-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import CurveDML.Proofs.PersistentFamily
import CurveDML.Proofs.OrbifoldEulerGap
import CurveDML.Proofs.SpecialClassification
import CurveDML.Proofs.FibreSquareBound
import CurveDML.Proofs.HeightsAndDML
import CurveDML.Proofs.HeightComparison
import CurveDML.Proofs.SemigroupReversibility
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Paper-Level Main Theorem Assemblies (Theorems D, B, A, and C)

Assembles the four main theorems of *Dynamical Mordell–Lang for curves in products of
independent rational orbits and the common iterate conjecture* by wiring the unconditional
pure-Mathlib core engines of Sections 2–10 into the explicit typed interfaces in
`CurveDML.Defs.Core` (zero custom axioms).
-/

public section

open scoped BigOperators

namespace CurveDML

private lemma exists_pow_gt_real (d : ℕ) (hd : 2 ≤ d) (B : ℝ) :
    ∃ N : ℕ, B < (d : ℝ) ^ N := by
  obtain ⟨N, hN⟩ := exists_nat_gt B
  refine ⟨N, lt_of_lt_of_le hN ?_⟩
  have hnat : N ≤ d ^ N := le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hd N)
  exact_mod_cast hnat

/-- Assembly of Theorem D (Sections 2–6): uniform self-fibre-product genus growth for
every nonspecial rational map of degree `≥ 2`. -/
theorem proof_thm_D_uniform_self_fibre_product_genus_growth
    (R : RationalMapSpace) (I : TheoremDInterface R)
    (f : R.Map) (hdeg : 2 ≤ R.deg f) (hns : ¬ R.isSpecial f) :
    ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ C : (I.selfSys f).F n,
      M * (I.compProjDeg f n C : ℝ) ≤ (2 * (I.compGenus f n C : ℤ) - 2 : ℤ) := by
  intro M
  by_contra hfail
  push Not at hfail
  let R₀ : ℝ := max 1 M
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  have hM_le : M ≤ R₀ := le_max_right 1 M
  let depth : ℕ → ℕ := fun m => Classical.choose (hfail m)
  have hdepth_ge : ∀ m, m ≤ depth m := fun m => (Classical.choose_spec (hfail m)).1
  let x : ∀ m : ℕ, (I.selfSys f).F (depth m) :=
    fun m => Classical.choose (Classical.choose_spec (hfail m)).2
  have hx_lt : ∀ m,
      ((2 * (I.compGenus f (depth m) (x m) : ℤ) - 2 : ℤ) : ℝ) <
        M * (I.compProjDeg f (depth m) (x m) : ℝ) :=
    fun m => Classical.choose_spec (Classical.choose_spec (hfail m)).2
  have hS : ∀ j : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ k : ℕ, ∀ hk : j + k = depth m,
      I.compGenus f j ((I.selfSys f).projStep j k (hk.symm ▸ x m)) ≤ 1 := by
    intro j
    obtain ⟨m₀, hm₀⟩ := exists_pow_gt_real (R.deg f) hdeg (R₀ * ((R.deg f : ℝ) ^ (2 * (j + 1))))
    refine ⟨m₀, fun m hm k hk => ?_⟩
    have hdepth_m : m₀ ≤ depth m := le_trans hm (hdepth_ge m)
    let C := hk.symm ▸ x m
    obtain ⟨s, hs1, hdeg_rel, hgen_rel⟩ := I.proj_compat f j k C
    have hratio := proof_lem_2_1_persistent_family_and_reciprocal_cycle_bound.1
      (R.deg f) (j + 1) (j + k + 1) s
      (I.compProjDeg f (j + k) C) (I.compProjDeg f j ((I.selfSys f).projStep j k C))
      (I.compGenus f (j + k) C) (I.compGenus f j ((I.selfSys f).projStep j k C))
      R₀ hdeg (by omega) hs1
      (I.compProjDeg_pos f (j + k) C)
      (I.compProjDeg_pos f j ((I.selfSys f).projStep j k C))
      (I.compProjDeg_le f j ((I.selfSys f).projStep j k C))
      (by simpa [show j + k + 1 - (j + 1) = k by omega] using hdeg_rel)
      hgen_rel hR₀_pos
      (by
        have hlt_C : ((2 * (I.compGenus f (j + k) C : ℤ) - 2 : ℤ) : ℝ) <
            M * (I.compProjDeg f (j + k) C : ℝ) := by
          have hcast_lt : ∀ (d₁ d₂ : ℕ) (h : d₁ = d₂) (c₁ : (I.selfSys f).F d₂),
              ((2 * (I.compGenus f d₂ c₁ : ℤ) - 2 : ℤ) : ℝ) < M * (I.compProjDeg f d₂ c₁ : ℝ) →
              ((2 * (I.compGenus f d₁ (h.symm ▸ c₁) : ℤ) - 2 : ℤ) : ℝ) <
                M * (I.compProjDeg f d₁ (h.symm ▸ c₁) : ℝ) := by
            intro d₁ d₂ h c₁ hc; subst h; exact hc
          exact hcast_lt (j + k) (depth m) hk (x m) (hx_lt m)
        have ha_nonneg : (0 : ℝ) ≤ (I.compProjDeg f (j + k) C : ℝ) := Nat.cast_nonneg _
        have hMR : M * (I.compProjDeg f (j + k) C : ℝ) ≤ R₀ * (I.compProjDeg f (j + k) C : ℝ) :=
          mul_le_mul_of_nonneg_right hM_le ha_nonneg
        have hcast : ((2 * (I.compGenus f (j + k) C : ℤ) - 2 : ℤ) : ℝ) =
            (2 * (I.compGenus f (j + k) C : ℤ) - 2 : ℝ) := by push_cast; ring
        linarith)
    apply hratio.2
    have hpow_le : (R.deg f : ℝ) ^ m₀ ≤ (R.deg f : ℝ) ^ (j + k + 1) := by
      have hd1 : (1 : ℝ) ≤ (R.deg f : ℝ) := by exact_mod_cast (show 1 ≤ R.deg f by omega)
      exact pow_le_pow_right₀ hd1 (by omega)
    have hpow_pos : (0 : ℝ) < (R.deg f : ℝ) ^ (j + k + 1) := by positivity
    linarith
  obtain ⟨seq, hcompat, hgen⟩ := proof_lem_2_1_persistent_family_and_reciprocal_cycle_bound.2.1
    (I.selfSys f) (fun j => {C : (I.selfSys f).F j | I.compGenus f j C ≤ 1})
    depth x (fun B => ⟨B, fun m hm => le_trans hm (hdepth_ge m)⟩) hS
  rcases I.persistent_dichotomy f hdeg ⟨seq, hcompat, hgen⟩ with
    ⟨C_Δ, N₀, hblock⟩ | ⟨c, hc0, hmon⟩ | ⟨p, q, hpdeg, hpell, hcheb⟩ | ⟨W, hWmark, hW0, hWsp, hWfin⟩
  · exact proof_lem_5_1_and_sec_6_orbifold_euler_gap_and_block_contradiction.2.2.2.2 C_Δ N₀ hblock
  · exact hns (hmon (proof_sec_6_special_classification_monomial_and_signed_chebyshev.2.1
      (R.deg f) c hdeg hc0))
  · exact hns (hcheb (proof_sec_6_special_classification_monomial_and_signed_chebyshev.2.2.2
      (R.deg f) p q (by omega) hpdeg hpell))
  · have hpar := (proof_lem_5_1_and_sec_6_orbifold_euler_gap_and_block_contradiction.2.2.2.1
      W hWmark).2 hW0
    have hcnt0 : W.count OrbWeight.infty = 0 :=
      Multiset.count_eq_zero.mpr (fun hmem => hWfin OrbWeight.infty hmem rfl)
    rcases hpar with ⟨h2, _⟩ | ⟨h1, _⟩ | ⟨_, hsig⟩
    · omega
    · omega
    · exact hns (hWsp hsig)

private lemma thm_B_r2_first_nonspecial
    (R : RationalMapSpace) (I : TheoremBInterface R)
    (f : Fin 2 → R.Map) (C : I.Curve 2) (c : ℝ) (h : ℕ)
    (hd0 : 2 ≤ R.deg (f 0)) (hd1 : 2 ≤ R.deg (f 1))
    (hns0 : ¬ R.isSpecial (f 0)) (hdom : I.dominatesAll C) (hc : 1 ≤ c) :
    ∃ B₀ : ℕ, ∀ n : Fin 2 → ℕ,
      IsComparableTuple (fun i => R.deg (f i)) c n →
      I.degSum1 f n C h ≤ B₀ ∧ I.degSum2 f n C h ≤ B₀ := by
  obtain ⟨p, q, C₀, hp, hq, hC₀, hfs⟩ := I.fibre_square_data f C c h hd0 hd1 hdom hc
  let M : ℝ := 2 * (q : ℝ) * C₀ + 1
  have hM_gt : 2 * (q : ℝ) * C₀ < M := by linarith
  have hM_nn : 0 ≤ M := by positivity
  obtain ⟨k, hk⟩ := proof_thm_D_uniform_self_fibre_product_genus_growth R I.toTheoremDInterface
    (f 0) hd0 hns0 M
  let B₀ : ℕ := Nat.ceil (max (2 * (q : ℝ) * ((R.deg (f 0) : ℝ) ^ k))
    (2 * (p : ℝ) * c * ((R.deg (f 0) : ℝ) ^ k)))
  refine ⟨B₀, fun n hcomp => ?_⟩
  obtain ⟨l, hDa, hEb, hcost⟩ := hfs n hcomp k M hM_nn hk
  have hDpos : 1 ≤ (R.deg (f 0)) ^ (n 0) := Nat.one_le_pow _ _ (by omega)
  have hEpos : 1 ≤ (R.deg (f 1)) ^ (n 1) := Nat.one_le_pow _ _ (by omega)
  by_cases ha0 : I.degSum1 f n C h = 0
  · have hl0 : l = 0 := by
      rw [ha0, mul_zero] at hDa
      exact (mul_eq_zero.mp hDa.symm).resolve_left (by omega)
    have hb0 : I.degSum2 f n C h = 0 := by
      rw [hl0, mul_zero] at hEb
      exact (mul_eq_zero.mp hEb).resolve_left (by omega)
    rw [ha0, hb0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · by_cases hb0 : I.degSum2 f n C h = 0
    · have hl0 : l = 0 := by
        rw [hb0, mul_zero] at hEb
        exact (mul_eq_zero.mp hEb.symm).resolve_left (by omega)
      have ha0' : I.degSum1 f n C h = 0 := by
        rw [hl0, mul_zero] at hDa
        exact (mul_eq_zero.mp hDa).resolve_left (by omega)
      exact absurd ha0' ha0
    · have ha1 : 1 ≤ I.degSum1 f n C h := Nat.pos_of_ne_zero ha0
      have hb1 : 1 ≤ I.degSum2 f n C h := Nat.pos_of_ne_zero hb0
      have hDE : ((R.deg (f 0) ^ n 0 : ℕ) : ℝ) ≤ c * ((R.deg (f 1) ^ n 1 : ℕ) : ℝ) := by
        simpa using hcomp 0 1
      have hED : ((R.deg (f 1) ^ n 1 : ℕ) : ℝ) ≤ c * ((R.deg (f 0) ^ n 0 : ℕ) : ℝ) := by
        simpa using hcomp 1 0
      have hbd := proof_sec_7_fibre_square_degree_sum_bound.2.2
        (R.deg (f 0)) k p q ((R.deg (f 0)) ^ (n 0)) ((R.deg (f 1)) ^ (n 1))
        (I.degSum1 f n C h) (I.degSum2 f n C h) l c C₀ M
        hd0 hp hq hDpos hEpos ha1 hb1 hc hC₀ hM_gt hDE hED hDa hEb hcost
      refine ⟨?_, ?_⟩
      · have hle : (I.degSum1 f n C h : ℝ) ≤ (B₀ : ℝ) :=
          le_trans hbd.2 (le_trans (le_max_right _ _) (Nat.le_ceil _))
        exact_mod_cast hle
      · have hle : (I.degSum2 f n C h : ℝ) ≤ (B₀ : ℝ) :=
          le_trans hbd.1 (le_trans (le_max_left _ _) (Nat.le_ceil _))
        exact_mod_cast hle

private lemma thm_B_r2_full
    (R : RationalMapSpace) (I : TheoremBInterface R)
    (f : Fin 2 → R.Map) (C : I.Curve 2) (c : ℝ) (h : ℕ)
    (hd0 : 2 ≤ R.deg (f 0)) (hd1 : 2 ≤ R.deg (f 1))
    (hns : ¬ R.isSpecial (f 0) ∨ ¬ R.isSpecial (f 1))
    (hdom : I.dominatesAll C) (hc : 1 ≤ c) :
    (∃ B₀ : ℕ, ∀ n : Fin 2 → ℕ,
      IsComparableTuple (fun i => R.deg (f i)) c n →
      I.degSum1 f n C h ≤ B₀ ∧ I.degSum2 f n C h ≤ B₀) ∧
    Set.Finite {Y : I.Curve 2 |
      ∃ n : Fin 2 → ℕ,
        IsComparableTuple (fun i => R.deg (f i)) c n ∧
        Y ∈ I.invComp f n C ∧ I.curveGenus Y ≤ h} := by
  have hB : ∃ B₀ : ℕ, ∀ n : Fin 2 → ℕ,
      IsComparableTuple (fun i => R.deg (f i)) c n →
      I.degSum1 f n C h ≤ B₀ ∧ I.degSum2 f n C h ≤ B₀ := by
    rcases hns with hns0 | hns1
    · exact thm_B_r2_first_nonspecial R I f C c h hd0 hd1 hns0 hdom hc
    · let f' : Fin 2 → R.Map := fun i => f (1 - i)
      have hf'0 : f' 0 = f 1 := by simp [f']
      have hf'1 : f' 1 = f 0 := by simp [f']
      obtain ⟨B₀, hB₀⟩ := thm_B_r2_first_nonspecial R I f' (I.swapCurve C) c h
        (hf'0 ▸ hd1) (hf'1 ▸ hd0) (hf'0 ▸ hns1) (I.swapCurve_dominates C hdom) hc
      refine ⟨B₀, fun n hcomp => ?_⟩
      let n' : Fin 2 → ℕ := fun i => n (1 - i)
      have hcomp' : IsComparableTuple (fun i => R.deg (f' i)) c n' := by
        intro i j
        exact hcomp (1 - i) (1 - j)
      have hsw := I.swapCurve_degSum f C h n
      have hres := hB₀ n' hcomp'
      have h1 : I.degSum1 f' n' (I.swapCurve C) h = I.degSum2 f n C h := hsw.1
      have h2 : I.degSum2 f' n' (I.swapCurve C) h = I.degSum1 f n C h := hsw.2
      exact ⟨h2 ▸ hres.2, h1 ▸ hres.1⟩
  refine ⟨hB, ?_⟩
  obtain ⟨B₀, hB₀⟩ := hB
  obtain ⟨N, W, chooseVal, hN, hsep⟩ := I.bezout_test_points f C c h B₀ hd0 hd1 hdom hc hB₀
  exact proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.2.1
    (I.Curve 2) R.Pt N (2 * B₀ ^ 2) W chooseVal _ hN
    (fun Y₁ hY₁ Y₂ hY₂ hne => hsep Y₁ Y₂ hY₁ hY₂ hne)

/-- Assembly of Theorem B (Sections 7–8): dimension-two uniform degree sum bound and
finiteness, and general-`r` geometric characterization of periodic curves. -/
theorem proof_thm_B_geometric_characterization_of_periodic_curves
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
         (∀ m, ∃ Y ∈ I.invComp f (seq m) C, I.curveGenus Y ≤ h)))) := by
  refine ⟨fun f C c h hd0 hd1 hns hdom hc => thm_B_r2_full R I f C c h hd0 hd1 hns hdom hc, ?_⟩
  intro r f C hr hdeg ⟨i₀, hns₀⟩ hdom
  constructor
  · rintro ⟨t, htpos, hper⟩
    refine ⟨1, I.curveGenus C, fun m i => (m + 1) * t i, le_rfl, ?_, ?_, ?_⟩
    · intro m₁ m₂ hEq
      have h0 : (m₁ + 1) * t i₀ = (m₂ + 1) * t i₀ := congrFun hEq i₀
      have hmul := Nat.eq_of_mul_eq_mul_right (htpos i₀) h0
      omega
    · intro m i j
      rw [one_mul]
      have heq : (R.deg (f i)) ^ (t i) = (R.deg (f j)) ^ (t j) :=
        I.periodic_deg_equal f t C hdom htpos hper i j
      have hpow : (R.deg (f i)) ^ ((m + 1) * t i) = (R.deg (f j)) ^ ((m + 1) * t j) := by
        rw [mul_comm (m + 1), mul_comm (m + 1), pow_mul, pow_mul, heq]
      exact_mod_cast hpow.le
    · intro m
      exact ⟨C, I.periodic_self_invComp f t C htpos hper (m + 1) (Nat.succ_pos m), le_rfl⟩
  · rintro ⟨c, h, seq, hc, hinj, hcomp, hlow⟩
    have hpair_fin : ∀ (j : Fin r) (hij : i₀ ≠ j),
        Set.Finite {Yij : I.Curve 2 |
          ∃ n : Fin 2 → ℕ,
            IsComparableTuple (fun k => R.deg (if k = 0 then f i₀ else f j)) c n ∧
            Yij ∈ I.invComp (fun k => if k = 0 then f i₀ else f j) n (I.pairProj C i₀ j hij) ∧
            I.curveGenus Yij ≤ h} := by
      intro j hij
      let fij : Fin 2 → R.Map := fun k => if k = 0 then f i₀ else f j
      have hres := thm_B_r2_full R I fij (I.pairProj C i₀ j hij) c h
        (by simpa [fij] using hdeg i₀)
        (by simpa [fij] using hdeg j)
        (Or.inl (by simpa [fij] using hns₀))
        (I.pairProj_dominates C i₀ j hij hdom) hc
      exact hres.2
    have hAllFin : Set.Finite {Y : I.Curve r |
        ∃ n : Fin r → ℕ,
          IsComparableTuple (fun i => R.deg (f i)) c n ∧
          Y ∈ I.invComp f n C ∧ I.curveGenus Y ≤ h} :=
      I.pair_projection_finiteness f C c h i₀ hr hdeg hdom hc hpair_fin
    let Yseq : ℕ → I.Curve r := fun m => Classical.choose (hlow m)
    have hYseq : ∀ m, Yseq m ∈ I.invComp f (seq m) C ∧ I.curveGenus (Yseq m) ≤ h :=
      fun m => Classical.choose_spec (hlow m)
    have hpig := (proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.2.2.1
      r (fun i => R.deg (f i)) c seq hdeg hc hinj hcomp).2
      (I.Curve r) _ Yseq hAllFin (fun m => ⟨seq m, hcomp m, (hYseq m).1, (hYseq m).2⟩)
    obtain ⟨m₁, m₂, hYeq, hlt⟩ := hpig
    refine ⟨fun i => seq m₂ i - seq m₁ i, fun i => Nat.sub_pos_of_lt (hlt i), ?_⟩
    exact I.same_invComp_implies_periodic f C (Yseq m₁) (seq m₁) (seq m₂) hlt
      (hYseq m₁).1 (hYeq ▸ (hYseq m₂).1)

private lemma thm_A_independent_core
    (R : RationalMapSpace) (I : TheoremAInterface R)
    (r : ℕ) (f : Fin r → R.Map) (C : I.Curve r) (a : Fin r → R.Pt)
    (hr : 2 ≤ r) (hdeg : ∀ i, 2 ≤ R.deg (f i)) (hdom : I.dominatesAll C)
    (hinf : ∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y}) :
    IsFiniteUnionBasicHitSets {n : Fin r → ℕ | evalMulti R f n a ∈ I.curvePoints C} := by
  by_cases hall : ∀ i, R.isSpecial (f i)
  · exact I.special_factors_dml f C a hr hdeg hall hdom hinf
  · push Not at hall
    obtain ⟨i₀, hns₀⟩ := hall
    have hcmp := comparable_of_height (R := R) f (I.curvePoints C) a hdeg hinf
      (I.moriwaki_height f C a hdom (fun i => le_trans (by decide : 1 ≤ 2) (hdeg i)))
    by_cases hunb : ∀ B : ℕ, ∃ n : Fin r → ℕ, (∀ i, B ≤ n i) ∧
        evalMulti R f n a ∈ I.curvePoints C
    · have hlow_all := I.faltings_low_genus f C a hr hdeg hdom hinf hunb
      obtain ⟨c₀, seq, hc₀, hinj, _, hcomp₀⟩ :=
        proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.2.2.2.1
          r (fun i => R.deg (f i)) (by omega) hdeg
      have hper_iff :=
        (proof_thm_B_geometric_characterization_of_periodic_curves R I.toTheoremBInterface).2
          r f C hr hdeg ⟨i₀, hns₀⟩ hdom
      obtain ⟨t, htpos, hper⟩ := hper_iff.mpr
        ⟨c₀, 1, seq, hc₀, hinj, hcomp₀, fun m => hlow_all (seq m)⟩
      obtain ⟨c, _, hcomp_hits⟩ := hcmp
      have hstep : ∀ n ∈ {n : Fin r → ℕ | evalMulti R f n a ∈ I.curvePoints C},
          (fun i => n i + t i) ∈ {n : Fin r → ℕ | evalMulti R f n a ∈ I.curvePoints C} := by
        intro n hn
        have heq : evalMulti R f (fun i => n i + t i) a =
            evalMulti R f t (evalMulti R f n a) := by
          funext i
          simp only [evalMulti, R.eval_iter]
          rw [add_comm (n i) (t i), Function.iterate_add_apply]
        change evalMulti R f (fun i => n i + t i) a ∈ I.curvePoints C
        rw [heq]
        exact I.periodic_forward_mem f t C hper _ hn
      exact finite_basic_of_comparable (fun i => R.deg (f i)) t c
        {n : Fin r → ℕ | evalMulti R f n a ∈ I.curvePoints C}
        (by omega) hdeg htpos
        (I.periodic_deg_equal f t C hdom htpos hper)
        hstep hcomp_hits
    · have hfin : Set.Finite {n : Fin r → ℕ | evalMulti R f n a ∈ I.curvePoints C} :=
        bounded_coord_of_comparable (R := R) f (I.curvePoints C) a hdeg hcmp hunb
      exact finite_basic_of_finite hfin

/-- Assembly of Theorem A (Section 9): independent-time and single-time dynamical
Mordell–Lang for dominant curves with infinite coordinate orbits. -/
theorem proof_thm_A_independent_time_and_single_time_dml
    (R : RationalMapSpace) (I : TheoremAInterface R) :
    (∀ (r : ℕ) (f : Fin r → R.Map) (C : I.Curve r) (a : Fin r → R.Pt),
      2 ≤ r → (∀ i, 2 ≤ R.deg (f i)) → I.dominatesAll C →
      (∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y}) →
      IsFiniteUnionBasicHitSets {n : Fin r → ℕ | evalMulti R f n a ∈ I.curvePoints C}) ∧
    (∀ (r : ℕ) (f : Fin r → R.Map) (C : I.Curve r) (a : Fin r → R.Pt),
      2 ≤ r → (∀ i, 1 ≤ R.deg (f i)) → I.dominatesAll C →
      (∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y}) →
      IsFiniteUnionArithProgAndFinite
        {n : ℕ | evalMulti R f (fun _ => n) a ∈ I.curvePoints C}) := by
  refine ⟨fun r f C a hr hdeg hdom hinf => thm_A_independent_core R I r f C a hr hdeg hdom hinf, ?_⟩
  intro r f C a hr hdeg hdom hinf
  by_cases hall2 : ∀ i, 2 ≤ R.deg (f i)
  · have hind := thm_A_independent_core R I r f C a hr hall2 hdom hinf
    exact proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.2.2.2.2.2.2.1
      r {n : Fin r → ℕ | evalMulti R f n a ∈ I.curvePoints C} hind
  · by_cases hall1 : ∀ i, R.deg (f i) = 1
    · exact I.all_linear_single_time f C a hall1
    · push Not at hall2 hall1
      obtain ⟨i₂, hi₂⟩ := hall2
      obtain ⟨i₁, hi₁⟩ := hall1
      have hdeg2 : R.deg (f i₂) = 1 := by have := hdeg i₂; omega
      have hdeg1 : 2 ≤ R.deg (f i₁) := by have := hdeg i₁; omega
      obtain ⟨h₁, _, α, β, hα, _, _, hsc, hnc, hcmp⟩ := I.moriwaki_height f C a hdom hdeg
      obtain ⟨C₁, hC₁, hsc₁⟩ := hsc i₁
      obtain ⟨C₂, hC₂, hsc₂⟩ := hsc i₂
      rw [hdeg2] at hsc₂
      have hfin_big := proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.1
        R.Pt (R.eval (f i₁)) (R.eval (f i₂)) h₁ (R.deg (f i₁)) C₁ C₂ α β (a i₁) (a i₂)
        hdeg1 hC₁ hC₂ hα hsc₁ hsc₂ (hnc i₁) (hinf i₁)
      have hsub : {n : ℕ | evalMulti R f (fun _ => n) a ∈ I.curvePoints C} ⊆
          {n : ℕ | h₁ ((R.eval (f i₁))^[n] (a i₁)) ≤ α * h₁ ((R.eval (f i₂))^[n] (a i₂)) + β} := by
        intro n hn
        change h₁ ((R.eval (f i₁))^[n] (a i₁)) ≤ α * h₁ ((R.eval (f i₂))^[n] (a i₂)) + β
        have h := hcmp _ hn i₁ i₂
        simpa only [evalMulti, R.eval_iter] using h
      have hfin : Set.Finite {n : ℕ | evalMulti R f (fun _ => n) a ∈ I.curvePoints C} :=
        hfin_big.subset hsub
      refine ⟨hfin.toFinset, ∅, fun _ => 0, fun _ => 1, by simp, ?_⟩
      ext n
      simp

private lemma thm_C_geometric_core
    (R : RationalMapSpace) (I : TheoremCInterface R)
    (A B : R.Map) (hdA : 2 ≤ R.deg A) (hdB : 2 ≤ R.deg B)
    (hlow : ∀ n m : ℕ, 0 < n → 0 < m →
      ∃ C ∈ I.invComp (fun i => if i = 0 then A else B)
              (fun i => if i = 0 then n else m) I.diagCurve,
        I.curveGenus C ≤ 1) :
    (R.isSpecial A ∧ R.isSpecial B) ∨
    (∃ k l : ℕ, 0 < k ∧ 0 < l ∧ R.iter A k = R.iter B l) := by
  by_cases hsp : R.isSpecial A ∧ R.isSpecial B
  · exact Or.inl hsp
  · right
    let f : Fin 2 → R.Map := fun i => if i = 0 then A else B
    have hfdeg : ∀ i : Fin 2, 2 ≤ R.deg (f i) := by
      intro i; fin_cases i <;> simpa [f]
    have hns : ∃ i₀ : Fin 2, ¬ R.isSpecial (f i₀) := by
      by_cases hA : R.isSpecial A
      · exact ⟨1, by simpa [f] using fun hB => hsp ⟨hA, hB⟩⟩
      · exact ⟨0, by simpa [f] using hA⟩
    obtain ⟨c, seq, hc, hinj, hpos, hcomp⟩ :=
      proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.2.2.2.1
        2 (fun i => R.deg (f i)) (by omega) hfdeg
    have hper_iff :=
      (proof_thm_B_geometric_characterization_of_periodic_curves R I.toTheoremBInterface).2
        2 f I.diagCurve le_rfl hfdeg hns I.diagCurve_dominates
    obtain ⟨t, htpos, hper⟩ := hper_iff.mpr
      ⟨c, 1, seq, hc, hinj, hcomp, fun m => by
        have hseq_eq : (fun i : Fin 2 => if i = 0 then seq m 0 else seq m 1) = seq m := by
          funext i; fin_cases i <;> rfl
        rw [← hseq_eq]
        exact hlow (seq m 0) (seq m 1) (hpos m 0) (hpos m 1)⟩
    have ht_eq : (fun i : Fin 2 => if i = 0 then t 0 else t 1) = t := by
      funext i; fin_cases i <;> rfl
    rw [← ht_eq] at hper
    refine ⟨t 0, t 1, htpos 0, htpos 1,
      (I.diagCurve_periodic_iff A B (t 0) (t 1) (htpos 0) (htpos 1)).mp hper⟩

/-- Assembly of Theorem C (Section 10): Common Iterate Conjecture, geometric low-genus
conjecture, and Pakovich's five-way semigroup equivalence (Conjectures 4.2, 4.3, 4.4, 5.1). -/
theorem proof_thm_C_common_iterate_and_pakovich_semigroup_equivalences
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
      (c1 ↔ c2) ∧ (c2 ↔ c3) ∧ (c3 ↔ c4) ∧ (c4 ↔ c5)) := by
  refine ⟨?_, fun A B hdA hdB hlow => thm_C_geometric_core R I A B hdA hdB hlow, ?_⟩
  · intro A B x₀ y₀ hdA hdB hinf_inter
    by_cases hsp : R.isSpecial A ∧ R.isSpecial B
    · exact I.pakovich_P23_thm_1_6 A B x₀ y₀ hdA hdB hsp.1 hsp.2 hinf_inter
    · let f : Fin 2 → R.Map := fun i => if i = 0 then A else B
      let a : Fin 2 → R.Pt := fun i => if i = 0 then x₀ else y₀
      have hfdeg : ∀ i : Fin 2, 2 ≤ R.deg (f i) := by
        intro i; fin_cases i <;> simpa [f]
      have hfinf : ∀ i : Fin 2, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y} := by
        intro i
        fin_cases i
        · exact hinf_inter.mono Set.inter_subset_left
        · exact hinf_inter.mono Set.inter_subset_right
      have hunb : ∀ M : ℕ, ∃ n : Fin 2 → ℕ, (∀ i, M ≤ n i) ∧
          evalMulti R f n a ∈ I.curvePoints I.diagCurve := by
        intro M
        let badA : Set R.Pt := (fun n : ℕ => (R.eval A)^[n] x₀) '' (Finset.range M : Set ℕ)
        let badB : Set R.Pt := (fun m : ℕ => (R.eval B)^[m] y₀) '' (Finset.range M : Set ℕ)
        have hbad_fin : (badA ∪ badB).Finite :=
          ((Finset.range M).finite_toSet.image _).union ((Finset.range M).finite_toSet.image _)
        obtain ⟨z, ⟨⟨n, hn⟩, ⟨m, hm⟩⟩, hnot⟩ := (hinf_inter.sdiff hbad_fin).nonempty
        have hnM : M ≤ n := by
          by_contra hlt
          exact hnot (Or.inl ⟨n, Finset.mem_range.mpr (by omega), hn⟩)
        have hmM : M ≤ m := by
          by_contra hlt
          exact hnot (Or.inr ⟨m, Finset.mem_range.mpr (by omega), hm⟩)
        refine ⟨fun i => if i = 0 then n else m, ?_, ?_⟩
        · intro i; fin_cases i <;> simpa
        · rw [I.diagCurve_points]
          simp only [evalMulti, f, a, R.eval_iter, ↓reduceIte, Fin.one_eq_zero_iff,
            Nat.reduceEqDiff]
          exact hn.trans hm.symm
      have hlow_all := I.faltings_low_genus f I.diagCurve a le_rfl hfdeg
        I.diagCurve_dominates hfinf hunb
      rcases thm_C_geometric_core R I A B hdA hdB
          (fun n m _ _ => hlow_all (fun i => if i = 0 then n else m)) with hsp' | hci
      · exact absurd hsp' hsp
      · exact hci
  · intro S hS_maps ⟨P₀, hdP₀, hnsP₀, hP₀_mem⟩
    have hsemi := proof_sec_10_semigroup_reversibility_and_special_counterexample.1 R.Pt S
    have h12 : (∃ m : FinitelyAdditiveProb S.carrier, IsTwoSidedInvariantMean S m) →
        (∃ m : FinitelyAdditiveProb S.carrier, IsLeftInvariantMean S m) := hsemi.1
    have h23 : (∃ m : FinitelyAdditiveProb S.carrier, IsLeftInvariantMean S m) →
        IsLeftReversible S := hsemi.2.1
    have h34 : IsLeftReversible S →
        (∀ A ∈ S.carrier, ∀ B ∈ S.carrier, HasCommonIterate A B) := by
      intro hrev
      have hwithP : ∀ g ∈ S.carrier, HasCommonIterate (R.eval P₀) g := by
        intro g hg
        obtain ⟨A, hdA, rfl⟩ := hS_maps g hg
        have hlow : ∀ n m : ℕ, 0 < n → 0 < m →
            ∃ C ∈ I.invComp (fun i => if i = 0 then P₀ else A)
                    (fun i => if i = 0 then n else m) I.diagCurve,
              I.curveGenus C ≤ 1 := by
          intro n m hn hm
          have hPn_mem : (R.eval P₀)^[n] ∈ S.carrier := S.iterate_mem hP₀_mem hn
          have hAm_mem : (R.eval A)^[m] ∈ S.carrier := S.iterate_mem hg hm
          obtain ⟨gx, hgx, gy, hgy, hEq⟩ := hrev _ hPn_mem _ hAm_mem
          obtain ⟨X, _, rfl⟩ := hS_maps gx hgx
          obtain ⟨Y, _, rfl⟩ := hS_maps gy hgy
          have hmapEq : R.comp (R.iter P₀ n) X = R.comp (R.iter A m) Y := by
            apply R.eval_ext
            intro x
            rw [R.eval_comp, R.eval_comp, R.eval_iter, R.eval_iter]
            exact congrFun hEq x
          obtain ⟨C, hCmem, hCg⟩ := I.semiconj_gives_rational_comp P₀ A X Y n m hn hm hmapEq
          exact ⟨C, hCmem, by omega⟩
        rcases thm_C_geometric_core R I P₀ A hdP₀ hdA hlow with hsp | ⟨k, l, hk, hl, hit⟩
        · exact absurd hsp.1 hnsP₀
        · refine ⟨k, l, hk, hl, ?_⟩
          funext x
          rw [← R.eval_iter, ← R.eval_iter, hit]
      intro g₁ hg₁ g₂ hg₂
      exact proof_sec_10_semigroup_reversibility_and_special_counterexample.2.1
        R.Pt (R.eval P₀) g₁ g₂ (hwithP g₁ hg₁) (hwithP g₂ hg₂)
    have h45 : (∀ A ∈ S.carrier, ∀ B ∈ S.carrier, HasCommonIterate A B) →
        ∃ P : R.Map, 2 ≤ R.deg P ∧ ¬ R.isSpecial P ∧ InCentralizerUnion S (R.eval P) := by
      intro hci
      exact ⟨P₀, hdP₀, hnsP₀, hsemi.2.2.2 (R.eval P₀) hP₀_mem hci⟩
    have h51 : (∃ P : R.Map, 2 ≤ R.deg P ∧ ¬ R.isSpecial P ∧ InCentralizerUnion S (R.eval P)) →
        (∃ m : FinitelyAdditiveProb S.carrier, IsTwoSidedInvariantMean S m) := by
      rintro ⟨P, hdP, hnsP, hcent⟩
      exact (I.pakovich_P22_thms_2_15_2_19 S P ⟨R.eval P₀, hP₀_mem⟩ hS_maps hdP hnsP hcent).2
    have h54 : (∃ P : R.Map, 2 ≤ R.deg P ∧ ¬ R.isSpecial P ∧ InCentralizerUnion S (R.eval P)) →
        (∀ A ∈ S.carrier, ∀ B ∈ S.carrier, HasCommonIterate A B) := by
      rintro ⟨P, hdP, hnsP, hcent⟩
      exact (I.pakovich_P22_thms_2_15_2_19 S P ⟨R.eval P₀, hP₀_mem⟩ hS_maps hdP hnsP hcent).1
    refine ⟨⟨h12, fun h2 => h51 (h45 (h34 (h23 h2)))⟩,
            ⟨h23, fun h3 => h12 (h51 (h45 (h34 h3)))⟩,
            ⟨h34, hsemi.2.2.1⟩,
            ⟨h45, h54⟩⟩

end CurveDML
