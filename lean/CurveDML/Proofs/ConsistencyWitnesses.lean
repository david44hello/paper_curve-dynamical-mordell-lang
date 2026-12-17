-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import CurveDML.Proofs.HeightsAndDML
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Consistency / Non-Vacuity Witnesses for `CurveDML`

Constructs an explicit, nontrivial concrete model (`modelR`, `modelCInterface`) over
`Pt = ℤ` and the monoid of dyadic power maps `z ↦ z^(2^k)` (`k : ℕ`, `deg = 2^k`, with
`isSpecial k := (k = 1)`, so `k = 1` gives a special degree-2 map and `k = 2` gives a
nonspecial degree-4 map), normalized multiplicative curves `x_i^{2^{C_i}} = x_j^{2^{C_j}}`,
logarithmic height `h₁(z) = log(max 1 |z|)`, and a constructive Følner/ultrafilter
two-sided invariant finitely additive probability mean on every nonempty subsemigroup.
This proves `nv_individual_curve_dml_interfaces` and `nv_joint_curve_dml_framework`
unconditionally from Lean's three standard axioms.
-/

public section

open scoped BigOperators

namespace CurveDML

private def modelEval (k : ℕ) (x : ℤ) : ℤ := x ^ (2 ^ k)

private lemma modelEval_comp (a b : ℕ) (x : ℤ) :
    modelEval (a + b) x = modelEval a (modelEval b x) := by
  unfold modelEval
  rw [pow_add, mul_comm (2 ^ a), pow_mul]

private lemma modelEval_iter (k n : ℕ) (x : ℤ) :
    modelEval (k * n) x = (modelEval k)^[n] x := by
  induction n with
  | zero => simp [modelEval]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, Nat.mul_succ, add_comm, modelEval_comp]

private lemma modelEval_ext (a b : ℕ) (h : ∀ x : ℤ, modelEval a x = modelEval b x) : a = b := by
  have h2 : (2 : ℤ) ^ (2 ^ a) = (2 : ℤ) ^ (2 ^ b) := h 2
  have hnat : (2 : ℕ) ^ (2 ^ a) = (2 : ℕ) ^ (2 ^ b) := by exact_mod_cast h2
  have hexp : 2 ^ a = 2 ^ b := Nat.pow_right_injective (by omega : 2 ≤ 2) hnat
  exact Nat.pow_right_injective (by omega : 2 ≤ 2) hexp

private abbrev modelR : RationalMapSpace where
  Pt := ℤ
  Map := ℕ
  eval := modelEval
  comp := fun a b => a + b
  iter := fun k n => k * n
  deg := fun k => 2 ^ k
  isSpecial := fun k => k = 1
  eval_comp := modelEval_comp
  deg_comp := fun a b => pow_add 2 a b
  eval_iter := modelEval_iter
  deg_iter := fun k n => by rw [← pow_mul]
  eval_ext := modelEval_ext

private noncomputable abbrev modelDInterface : TheoremDInterface modelR where
  selfSys := fun _ =>
    { F := fun _ => Unit
      instFinite := fun _ => inferInstance
      proj := fun _ _ => () }
  compGenus := fun f j _ => (modelR.deg f) ^ (j + 1) + 1
  compProjDeg := fun _ _ _ => 1
  compProjDeg_pos := fun _ _ _ => le_rfl
  compProjDeg_le := fun f j _ => by
    change 1 ≤ (2 ^ f) ^ (j + 1)
    exact Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  proj_compat := fun f j k _ => by
    refine ⟨(modelR.deg f) ^ k, Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega)), ?_, ?_⟩
    · simp
    · have hpow : (modelR.deg f) ^ k * (modelR.deg f) ^ (j + 1) =
          (modelR.deg f) ^ (j + k + 1) := by
        rw [← pow_add]; congr 1; omega
      have hpowZ : ((modelR.deg f) ^ k : ℤ) * ((modelR.deg f) ^ (j + 1) : ℤ) =
          ((modelR.deg f) ^ (j + k + 1) : ℤ) := by exact_mod_cast hpow
      push_cast
      linarith
  persistent_dichotomy := fun f hdeg ⟨_, _, hgen⟩ => by
    have h0 := hgen 0
    change (modelR.deg f) ^ 1 + 1 ≤ 1 at h0
    rw [pow_one] at h0
    omega

private abbrev ModelCurve (r : ℕ) : Type :=
  {C : Fin r → ℕ // r = 0 ∨ ∃ i : Fin r, C i = 0}

private def modelCurvePoints {r : ℕ} (C : ModelCurve r) : Set (Fin r → ℤ) :=
  {x | ∀ i j, (x i) ^ (2 ^ (C.1 i)) = (x j) ^ (2 ^ (C.1 j))}

private noncomputable def normTuple {r : ℕ} (v : Fin r → ℕ) : ModelCurve r :=
  if hr : r = 0 then
    ⟨v, Or.inl hr⟩
  else
    let ne : (Finset.univ.image v).Nonempty :=
      ⟨v ⟨0, Nat.pos_of_ne_zero hr⟩,
       Finset.mem_image.mpr ⟨⟨0, Nat.pos_of_ne_zero hr⟩, Finset.mem_univ _, rfl⟩⟩
    let m := (Finset.univ.image v).min' ne
    ⟨fun i => v i - m, Or.inr (by
      have hm_mem : m ∈ Finset.univ.image v := Finset.min'_mem _ ne
      obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hm_mem
      exact ⟨i₀, by dsimp only; rw [hi₀, Nat.sub_self]⟩)⟩

private lemma normTuple_shift {r : ℕ} (C : ModelCurve r) (s : ℕ) :
    normTuple (fun i => C.1 i + s) = C := by
  apply Subtype.ext
  funext i
  by_cases hr : r = 0
  · exact Fin.elim0 (hr ▸ i)
  · rcases C.2 with h0 | ⟨i₀, hi₀⟩
    · exact absurd h0 hr
    · have hne : (Finset.univ.image (fun j : Fin r => C.1 j + s)).Nonempty :=
        ⟨C.1 i₀ + s, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩
      have hmin : (Finset.univ.image (fun j : Fin r => C.1 j + s)).min' hne = s := by
        apply le_antisymm
        · have hs_mem : s ∈ Finset.univ.image (fun j : Fin r => C.1 j + s) :=
            Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, by rw [hi₀, zero_add]⟩
          exact Finset.min'_le _ s hs_mem
        · refine Finset.le_min' _ _ _ (fun y hy => ?_)
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
          omega
      dsimp only [normTuple]
      simp only [hr, ↓reduceDIte]
      rw [hmin, Nat.add_sub_cancel]

private lemma normTuple_eq_diff {r : ℕ} (v₁ v₂ : Fin r → ℕ) (h : normTuple v₁ = normTuple v₂) :
    ∃ m₁ m₂ : ℕ, (∀ i, m₁ ≤ v₁ i) ∧ (∀ i, m₂ ≤ v₂ i) ∧ ∀ i, v₁ i - m₁ = v₂ i - m₂ := by
  by_cases hr : r = 0
  · refine ⟨0, 0, fun i => Fin.elim0 (hr ▸ i), fun i => Fin.elim0 (hr ▸ i),
      fun i => Fin.elim0 (hr ▸ i)⟩
  · have hval : (normTuple v₁).1 = (normTuple v₂).1 := congrArg Subtype.val h
    dsimp only [normTuple] at hval
    simp only [hr, ↓reduceDIte] at hval
    refine ⟨_, _, ?_, ?_, fun i => congrFun hval i⟩
    · intro i
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · intro i
      exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

private lemma model_comparable_exp_diff (a b : ℕ) (c : ℝ) (hc : 1 ≤ c)
    (h1 : ((2 : ℝ) ^ a) ≤ c * ((2 : ℝ) ^ b)) :
    a ≤ b + Nat.ceil (Real.log c / Real.log 2) := by
  set K := Nat.ceil (Real.log c / Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hK : Real.log c / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hlogc : Real.log c ≤ (K : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp hK
  have hc_le : c ≤ (2 : ℝ) ^ K := by
    have hexp := Real.exp_le_exp.mpr hlogc
    rw [Real.exp_log hcpos] at hexp
    have h2K : Real.exp ((K : ℝ) * Real.log 2) = (2 : ℝ) ^ K := by
      rw [mul_comm (K : ℝ) (Real.log 2), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
          Real.rpow_natCast]
    rwa [h2K] at hexp
  have hpow : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (b + K) := by
    calc
      (2 : ℝ) ^ a ≤ c * (2 : ℝ) ^ b := h1
      _ ≤ (2 : ℝ) ^ K * (2 : ℝ) ^ b := mul_le_mul_of_nonneg_right hc_le (by positivity)
      _ = (2 : ℝ) ^ (b + K) := by rw [pow_add, mul_comm]
  have hnat : (2 : ℕ) ^ a ≤ (2 : ℕ) ^ (b + K) := by exact_mod_cast hpow
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hnat

private noncomputable abbrev modelBInterface : TheoremBInterface modelR where
  toTheoremDInterface := modelDInterface
  Curve := ModelCurve
  curvePoints := modelCurvePoints
  dominatesAll := fun _ => True
  curveGenus := fun _ => 0
  invComp := fun f n C => {normTuple (fun i => C.1 i + f i * n i)}
  isPeriodic := fun f t _ => ∀ i j, f i * t i = f j * t j
  same_invComp_implies_periodic := fun f C Y n₁ n₂ hlt hY1 hY2 => by
    have h1 : Y = normTuple (fun i => C.1 i + f i * n₁ i) := hY1
    have h2 : Y = normTuple (fun i => C.1 i + f i * n₂ i) := hY2
    obtain ⟨m₁, m₂, hm₁, hm₂, heq⟩ := normTuple_eq_diff _ _ (h1.symm.trans h2)
    intro i j
    have hsub_i : f i * (n₂ i - n₁ i) = f i * n₂ i - f i * n₁ i := Nat.mul_sub_left_distrib _ _ _
    have hsub_j : f j * (n₂ j - n₁ j) = f j * n₂ j - f j * n₁ j := Nat.mul_sub_left_distrib _ _ _
    have hle_i : f i * n₁ i ≤ f i * n₂ i := Nat.mul_le_mul_left _ (hlt i).le
    have hle_j : f j * n₁ j ≤ f j * n₂ j := Nat.mul_le_mul_left _ (hlt j).le
    have hi : (C.1 i + f i * n₁ i) - m₁ = (C.1 i + f i * n₂ i) - m₂ := heq i
    have hj : (C.1 j + f j * n₁ j) - m₁ = (C.1 j + f j * n₂ j) - m₂ := heq j
    have h1i : m₁ ≤ C.1 i + f i * n₁ i := hm₁ i
    have h2i : m₂ ≤ C.1 i + f i * n₂ i := hm₂ i
    have h1j : m₁ ≤ C.1 j + f j * n₁ j := hm₁ j
    have h2j : m₂ ≤ C.1 j + f j * n₂ j := hm₂ j
    have hEq_i : (f i * n₂ i - f i * n₁ i) + m₁ = m₂ := by
      have hsub1 : (C.1 i + f i * n₁ i) - m₁ + m₁ = C.1 i + f i * n₁ i := Nat.sub_add_cancel h1i
      have hsub2 : (C.1 i + f i * n₂ i) - m₂ + m₂ = C.1 i + f i * n₂ i := Nat.sub_add_cancel h2i
      have htot : C.1 i + f i * n₁ i + m₂ = C.1 i + f i * n₂ i + m₁ := by
        calc
          C.1 i + f i * n₁ i + m₂ = (C.1 i + f i * n₁ i) - m₁ + m₁ + m₂ := by rw [hsub1]
          _ = (C.1 i + f i * n₂ i) - m₂ + m₂ + m₁ := by rw [hi]; ring
          _ = C.1 i + f i * n₂ i + m₁ := by rw [hsub2]
      have h1 : f i * n₁ i + m₂ = f i * n₂ i + m₁ := by simpa [add_assoc] using htot
      have h2 : f i * n₁ i + ((f i * n₂ i - f i * n₁ i) + m₁) = f i * n₁ i + m₂ := by
        rw [← add_assoc, Nat.add_sub_of_le hle_i, h1]
      exact Nat.add_left_cancel h2
    have hEq_j : (f j * n₂ j - f j * n₁ j) + m₁ = m₂ := by
      have hsub1 : (C.1 j + f j * n₁ j) - m₁ + m₁ = C.1 j + f j * n₁ j := Nat.sub_add_cancel h1j
      have hsub2 : (C.1 j + f j * n₂ j) - m₂ + m₂ = C.1 j + f j * n₂ j := Nat.sub_add_cancel h2j
      have htot : C.1 j + f j * n₁ j + m₂ = C.1 j + f j * n₂ j + m₁ := by
        calc
          C.1 j + f j * n₁ j + m₂ = (C.1 j + f j * n₁ j) - m₁ + m₁ + m₂ := by rw [hsub1]
          _ = (C.1 j + f j * n₂ j) - m₂ + m₂ + m₁ := by rw [hj]; ring
          _ = C.1 j + f j * n₂ j + m₁ := by rw [hsub2]
      have h1 : f j * n₁ j + m₂ = f j * n₂ j + m₁ := by simpa [add_assoc] using htot
      have h2 : f j * n₁ j + ((f j * n₂ j - f j * n₁ j) + m₁) = f j * n₁ j + m₂ := by
        rw [← add_assoc, Nat.add_sub_of_le hle_j, h1]
      exact Nat.add_left_cancel h2
    rw [hsub_i, hsub_j]
    exact Nat.add_right_cancel (hEq_i.trans hEq_j.symm)
  periodic_deg_equal := fun f t _ _ _ hper i j => by
    change (2 ^ (f i)) ^ (t i) = (2 ^ (f j)) ^ (t j)
    rw [← pow_mul, ← pow_mul, hper i j]
  periodic_self_invComp := fun {r} f t C _ hper m _ => by
    change C = normTuple (fun i => C.1 i + f i * (m * t i))
    by_cases hr : r = 0
    · apply Subtype.ext; funext i; exact Fin.elim0 (hr ▸ i)
    · let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
      have hstep : (fun i => C.1 i + f i * (m * t i)) = fun i => C.1 i + m * (f i₀ * t i₀) := by
        funext i
        have hEq : f i * (m * t i) = m * (f i₀ * t i₀) := by
          rw [mul_left_comm, hper i i₀]
        rw [hEq]
      rw [hstep, normTuple_shift]
  periodic_forward_mem := fun f t C hper x hx => by
    intro i j
    simp only [evalMulti, modelEval]
    have hbase : (x i) ^ (2 ^ C.1 i) = (x j) ^ (2 ^ C.1 j) := hx i j
    have h1 : ((x i) ^ (2 ^ (f i * t i))) ^ (2 ^ C.1 i) =
        ((x i) ^ (2 ^ C.1 i)) ^ (2 ^ (f i * t i)) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have h2 : ((x j) ^ (2 ^ (f j * t j))) ^ (2 ^ C.1 j) =
        ((x j) ^ (2 ^ C.1 j)) ^ (2 ^ (f j * t j)) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h1, h2, hbase, hper i j]
  degSum1 := fun _ _ _ _ => 0
  degSum2 := fun _ _ _ _ => 0
  fibre_square_data := fun _ _ _ _ _ _ _ _ =>
    ⟨1, 1, 0, le_rfl, le_rfl, le_rfl, fun _ _ _ _ _ _ => ⟨0, by simp, by simp, by simp⟩⟩
  swapCurve := fun C =>
    ⟨fun i => C.1 (1 - i), Or.inr (by
      rcases C.2 with h0 | ⟨i₀, hi₀⟩
      · omega
      · exact ⟨1 - i₀, by simpa [sub_sub_cancel] using hi₀⟩)⟩
  swapCurve_dominates := fun _ _ => trivial
  swapCurve_degSum := fun _ _ _ _ => ⟨rfl, rfl⟩
  bezout_test_points := fun f C c _ B₀ _ _ _ hc _ => by
    set K := Nat.ceil (Real.log c / Real.log 2)
    set M := C.1 0 + C.1 1 + K
    let box : Finset (Fin 2 → ℕ) :=
      Fintype.piFinset (fun _ : Fin 2 => Finset.range (M + 1))
    let enc : ModelCurve 2 → ℤ := fun Y =>
      if Y.1 0 ≤ M ∧ Y.1 1 ≤ M then (Y.1 0 : ℤ) + ((M + 1 : ℕ) : ℤ) * (Y.1 1 : ℤ) else 0
    let W0 : Finset ℤ := insert 0 (box.image (fun v => (v 0 : ℤ) + ((M + 1 : ℕ) : ℤ) * (v 1 : ℤ)))
    have henc_mem : ∀ Y : ModelCurve 2, enc Y ∈ W0 := by
      intro Y
      dsimp only [enc, W0]
      split_ifs with hle
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_image.mpr ⟨Y.1, ?_, rfl⟩
        rw [Fintype.mem_piFinset]
        intro i
        fin_cases i
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle.1)
        · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle.2)
      · exact Finset.mem_insert_self _ _
    have hY_le : ∀ Y : ModelCurve 2, ∀ n : Fin 2 → ℕ,
        IsComparableTuple (fun i => modelR.deg (f i)) c n →
        Y = normTuple (fun i => C.1 i + f i * n i) →
        Y.1 0 ≤ M ∧ Y.1 1 ≤ M := by
      intro Y n hcomp hY
      have h01 : ((2 : ℝ) ^ (f 0 * n 0)) ≤ c * ((2 : ℝ) ^ (f 1 * n 1)) := by
        have h := hcomp 0 1
        simpa [pow_mul] using h
      have h10 : ((2 : ℝ) ^ (f 1 * n 1)) ≤ c * ((2 : ℝ) ^ (f 0 * n 0)) := by
        have h := hcomp 1 0
        simpa [pow_mul] using h
      have hd01 := model_comparable_exp_diff (f 0 * n 0) (f 1 * n 1) c hc h01
      have hd10 := model_comparable_exp_diff (f 1 * n 1) (f 0 * n 0) c hc h10
      have hne2 : (Finset.univ.image (fun i : Fin 2 => C.1 i + f i * n i)).Nonempty :=
        ⟨C.1 0 + f 0 * n 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      have hmin : (Finset.univ.image (fun i : Fin 2 => C.1 i + f i * n i)).min' hne2 =
          min (C.1 0 + f 0 * n 0) (C.1 1 + f 1 * n 1) := by
        apply le_antisymm
        · exact le_min
            (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
            (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩))
        · refine Finset.le_min' _ _ _ (fun y hy => ?_)
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          fin_cases i
          · exact min_le_left _ _
          · exact min_le_right _ _
      have hY0 : Y.1 0 = (C.1 0 + f 0 * n 0) - min (C.1 0 + f 0 * n 0) (C.1 1 + f 1 * n 1) := by
        rw [hY]; dsimp only [normTuple]; simp only [OfNat.ofNat_ne_zero, ↓reduceDIte]; rw [hmin]
      have hY1 : Y.1 1 = (C.1 1 + f 1 * n 1) - min (C.1 0 + f 0 * n 0) (C.1 1 + f 1 * n 1) := by
        rw [hY]; dsimp only [normTuple]; simp only [OfNat.ofNat_ne_zero, ↓reduceDIte]; rw [hmin]
      omega
    refine ⟨2 * B₀ ^ 2 + 1, fun _ => W0, fun Y _ => ⟨enc Y, henc_mem Y⟩, by omega, ?_⟩
    intro Y₁ Y₂ ⟨n₁, hcomp₁, hY₁, _⟩ ⟨n₂, hcomp₂, hY₂, _⟩ hne
    have hle₁ := hY_le Y₁ n₁ hcomp₁ hY₁
    have hle₂ := hY_le Y₂ n₂ hcomp₂ hY₂
    have henc_ne : enc Y₁ ≠ enc Y₂ := by
      intro hEq
      dsimp only [enc] at hEq
      simp only [hle₁, hle₂, and_self, ↓reduceIte] at hEq
      have h1 : Y₁.1 1 = Y₂.1 1 := by
        by_contra h1ne
        have hY10 : (Y₁.1 0 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hle₁.1
        have hY20 : (Y₂.1 0 : ℤ) ≤ (M : ℤ) := by exact_mod_cast hle₂.1
        push_cast at hEq
        rcases lt_or_gt_of_ne h1ne with hlt | hgt
        · have hltZ : (Y₁.1 1 : ℤ) + 1 ≤ (Y₂.1 1 : ℤ) := by exact_mod_cast hlt
          nlinarith
        · have hgtZ : (Y₂.1 1 : ℤ) + 1 ≤ (Y₁.1 1 : ℤ) := by exact_mod_cast hgt
          nlinarith
      have h0 : Y₁.1 0 = Y₂.1 0 := by rw [h1] at hEq; omega
      apply hne
      apply Subtype.ext
      funext i
      fin_cases i
      · exact h0
      · exact h1
    have hemp : IsEmpty {j : Fin (2 * B₀ ^ 2 + 1) //
        (⟨enc Y₁, henc_mem Y₁⟩ : {w : ℤ // w ∈ W0}) = ⟨enc Y₂, henc_mem Y₂⟩} :=
      ⟨fun ⟨_, hEq⟩ => henc_ne (congrArg Subtype.val hEq)⟩
    rw [Nat.card_eq_zero.mpr (Or.inl hemp)]
    exact Nat.zero_le _
  pairProj := fun C i₀ j _ => normTuple (fun k : Fin 2 => if k = 0 then C.1 i₀ else C.1 j)
  pairProj_dominates := fun _ _ _ _ _ => trivial
  pair_projection_finiteness := fun {r} f C c _ i₀ hr _ _ hc _ => by
    set K := Nat.ceil (Real.log c / Real.log 2)
    set Cmax := (Finset.univ.image C.1).max'
      ⟨C.1 i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩
    set M := Cmax + K
    have hsub : {Y : ModelCurve r |
        ∃ n : Fin r → ℕ, IsComparableTuple (fun i => modelR.deg (f i)) c n ∧
          Y = normTuple (fun i => C.1 i + f i * n i)} ⊆
        {Y : ModelCurve r | ∀ i : Fin r, Y.1 i ≤ M} := by
      rintro Y ⟨n, hcomp, rfl⟩ i
      have hrne : r ≠ 0 := by omega
      dsimp only [normTuple]
      simp only [hrne, ↓reduceDIte]
      have hne : (Finset.univ.image (fun j : Fin r => C.1 j + f j * n j)).Nonempty :=
        ⟨C.1 i₀ + f i₀ * n i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩
      have hm_mem := Finset.min'_mem _ hne
      obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hm_mem
      have hij : ((2 : ℝ) ^ (f i * n i)) ≤ c * ((2 : ℝ) ^ (f j₀ * n j₀)) := by
        have h := hcomp i j₀
        simpa [pow_mul] using h
      have hdiff := model_comparable_exp_diff (f i * n i) (f j₀ * n j₀) c hc hij
      have hCi : C.1 i ≤ Cmax :=
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      change (C.1 i + f i * n i) -
        (Finset.univ.image (fun j : Fin r => C.1 j + f j * n j)).min' hne ≤ M
      rw [← hj₀]
      omega
    have hbox_fin : Set.Finite {Y : ModelCurve r | ∀ i : Fin r, Y.1 i ≤ M} := by
      let Sfin : Finset (Fin r → ℕ) := Fintype.piFinset (fun _ : Fin r => Finset.range (M + 1))
      have hinj : Function.Injective (Subtype.val : ModelCurve r → (Fin r → ℕ)) :=
        Subtype.val_injective
      refine (Sfin.finite_toSet.preimage (hinj.injOn)).subset ?_
      intro Y hY
      change Y.1 ∈ (Sfin : Set (Fin r → ℕ))
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hY i))
    exact hbox_fin.subset (by
      rintro Y ⟨n, hcomp, hY, _⟩
      exact hsub ⟨n, hcomp, hY⟩)

private noncomputable def modelH1 (z : ℤ) : ℝ :=
  Real.log (max 1 (Int.natAbs z : ℝ))

private lemma modelH1_nonneg (z : ℤ) : 0 ≤ modelH1 z :=
  Real.log_nonneg (le_max_left 1 _)

private lemma modelH1_pow (z : ℤ) (d : ℕ) :
    modelH1 (z ^ d) = (d : ℝ) * modelH1 z := by
  unfold modelH1
  have habs : (Int.natAbs (z ^ d) : ℝ) = (Int.natAbs z : ℝ) ^ d := by
    rw [Int.natAbs_pow, Nat.cast_pow]
  have hmax : max (1 : ℝ) ((Int.natAbs z : ℝ) ^ d) = (max (1 : ℝ) (Int.natAbs z : ℝ)) ^ d := by
    by_cases hz : (Int.natAbs z : ℝ) ≤ 1
    · rw [max_eq_left hz, one_pow, max_eq_left (pow_le_one₀ (Nat.cast_nonneg _) hz)]
    · push Not at hz
      rw [max_eq_right hz.le, max_eq_right (one_le_pow₀ hz.le)]
  rw [habs, hmax, Real.log_pow]

private lemma modelH1_northcott (B : ℝ) : Set.Finite {z : ℤ | modelH1 z ≤ B} := by
  let N : ℕ := Nat.ceil (Real.exp B)
  refine ((Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet).subset ?_
  intro z hz
  rw [Finset.mem_coe, Finset.mem_Icc]
  have h1 : Real.log (max 1 (Int.natAbs z : ℝ)) ≤ B := hz
  have h2 : max 1 (Int.natAbs z : ℝ) ≤ Real.exp B := by
    have := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))] at this
  have h3 : (Int.natAbs z : ℝ) ≤ (N : ℝ) :=
    le_trans (le_max_right 1 _) (le_trans h2 (Nat.le_ceil _))
  have h4 : Int.natAbs z ≤ N := by exact_mod_cast h3
  omega

private lemma model_special_dml {r : ℕ} (f : Fin r → ℕ) (C : ModelCurve r) (a : Fin r → ℤ)
    (hr : 2 ≤ r) (hsp : ∀ i, f i = 1)
    (hinf : ∀ i, Set.Infinite {y : ℤ | ∃ n : ℕ, (modelEval (f i))^[n] (a i) = y}) :
    IsFiniteUnionBasicHitSets
      {n : Fin r → ℕ | evalMulti modelR f n a ∈ modelCurvePoints C} := by
  let hi0 : Fin r := ⟨0, by omega⟩
  have hpos_h : ∀ i : Fin r, 0 < modelH1 (a i) := by
    intro i
    by_contra hle
    have h0 : modelH1 (a i) = 0 := le_antisymm (not_lt.mp hle) (modelH1_nonneg _)
    have ha_le : Int.natAbs (a i) ≤ 1 := by
      unfold modelH1 at h0
      have hmax : max (1 : ℝ) (Int.natAbs (a i) : ℝ) = 1 := by
        have := congrArg Real.exp h0
        rwa [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)), Real.exp_zero] at this
      have : (Int.natAbs (a i) : ℝ) ≤ 1 := hmax ▸ le_max_right 1 _
      exact_mod_cast this
    have hfin : Set.Finite {y : ℤ | ∃ n : ℕ, (modelEval (f i))^[n] (a i) = y} := by
      refine (({-1, 0, 1} : Finset ℤ).finite_toSet).subset ?_
      rintro y ⟨n, rfl⟩
      rw [← modelEval_iter]
      unfold modelEval
      have habs : Int.natAbs ((a i) ^ (2 ^ (f i * n))) ≤ 1 := by
        rw [Int.natAbs_pow]
        exact pow_le_one₀ (Nat.zero_le _) ha_le
      change (a i) ^ (2 ^ (f i * n)) ∈ ({-1, 0, 1} : Finset ℤ)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact hinf i hfin
  set S : Set (Fin r → ℕ) :=
    {n : Fin r → ℕ | evalMulti modelR f n a ∈ modelCurvePoints C}
  by_cases hemp : S = ∅
  · refine ⟨∅, fun _ _ => 0, fun _ => ⊥, ?_⟩
    simp [hemp]
  · obtain ⟨n₀, hn₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
    have hstep : ∀ n ∈ S, (fun i => n i + 1) ∈ S := by
      intro n hn i j
      have hbase : ((a i) ^ (2 ^ (f i * n i))) ^ (2 ^ C.1 i) =
          ((a j) ^ (2 ^ (f j * n j))) ^ (2 ^ C.1 j) := hn i j
      change ((a i) ^ (2 ^ (f i * (n i + 1)))) ^ (2 ^ C.1 i) =
          ((a j) ^ (2 ^ (f j * (n j + 1)))) ^ (2 ^ C.1 j)
      have hi_eq : f i * (n i + 1) = f i * n i + 1 := by rw [hsp i]; ring
      have hj_eq : f j * (n j + 1) = f j * n j + 1 := by rw [hsp j]; ring
      rw [hi_eq, hj_eq, pow_succ, pow_succ]
      calc
        ((a i) ^ (2 ^ (f i * n i) * 2)) ^ (2 ^ C.1 i)
            = (((a i) ^ (2 ^ (f i * n i))) ^ (2 ^ C.1 i)) ^ 2 := by
                rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
        _ = (((a j) ^ (2 ^ (f j * n j))) ^ (2 ^ C.1 j)) ^ 2 := by rw [hbase]
        _ = ((a j) ^ (2 ^ (f j * n j) * 2)) ^ (2 ^ C.1 j) := by
                rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    have hlog_eq : ∀ n ∈ S, ∀ i j : Fin r,
        ((2 : ℝ) ^ (C.1 i + n i)) * modelH1 (a i) =
        ((2 : ℝ) ^ (C.1 j + n j)) * modelH1 (a j) := by
      intro n hn i j
      have hEq : ((a i) ^ (2 ^ (f i * n i))) ^ (2 ^ C.1 i) =
          ((a j) ^ (2 ^ (f j * n j))) ^ (2 ^ C.1 j) := hn i j
      rw [hsp i, hsp j, one_mul, one_mul] at hEq
      have hH := congrArg modelH1 hEq
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, modelH1_pow, modelH1_pow] at hH
      simpa [add_comm] using hH
    have hdiff_eq : ∀ n ∈ S, ∀ i : Fin r, (n i : ℤ) - (n hi0 : ℤ) = (n₀ i : ℤ) - (n₀ hi0 : ℤ) := by
      intro n hn i
      have h1 := hlog_eq n hn i hi0
      have h2 := hlog_eq n₀ hn₀ i hi0
      have hmul : ((2 : ℝ) ^ (C.1 i + n i)) * ((2 : ℝ) ^ (C.1 hi0 + n₀ hi0)) =
          ((2 : ℝ) ^ (C.1 i + n₀ i)) * ((2 : ℝ) ^ (C.1 hi0 + n hi0)) := by
        have hpos : 0 < modelH1 (a i) * modelH1 (a hi0) := mul_pos (hpos_h i) (hpos_h hi0)
        apply mul_right_cancel₀ hpos.ne'
        calc
          ((2 : ℝ) ^ (C.1 i + n i)) * ((2 : ℝ) ^ (C.1 hi0 + n₀ hi0)) *
              (modelH1 (a i) * modelH1 (a hi0))
              = (((2 : ℝ) ^ (C.1 i + n i)) * modelH1 (a i)) *
                (((2 : ℝ) ^ (C.1 hi0 + n₀ hi0)) * modelH1 (a hi0)) := by ring
          _ = (((2 : ℝ) ^ (C.1 hi0 + n hi0)) * modelH1 (a hi0)) *
              (((2 : ℝ) ^ (C.1 i + n₀ i)) * modelH1 (a i)) := by rw [h1, ← h2]
          _ = ((2 : ℝ) ^ (C.1 i + n₀ i)) * ((2 : ℝ) ^ (C.1 hi0 + n hi0)) *
              (modelH1 (a i) * modelH1 (a hi0)) := by ring
      rw [← pow_add, ← pow_add] at hmul
      have hnat : (2 : ℕ) ^ ((C.1 i + n i) + (C.1 hi0 + n₀ hi0)) =
          (2 : ℕ) ^ ((C.1 i + n₀ i) + (C.1 hi0 + n hi0)) := by exact_mod_cast hmul
      have hexp := Nat.pow_right_injective (by omega : 2 ≤ 2) hnat
      omega
    set B := (Finset.univ.image n₀).max'
      ⟨n₀ hi0, Finset.mem_image.mpr ⟨hi0, Finset.mem_univ _, rfl⟩⟩
    have hcomp : ∀ n ∈ S, IsComparableTuple (fun i => modelR.deg (f i))
        ((2 : ℝ) ^ (2 * B)) n := by
      intro n hn i j
      have hdi := hdiff_eq n hn i
      have hdj := hdiff_eq n hn j
      have hiB : n₀ i ≤ B := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      have hjB : n₀ j ≤ B := Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      have hni : n i ≤ n j + 2 * B := by omega
      change ((2 ^ f i : ℕ) : ℝ) ^ (n i) ≤ (2 : ℝ) ^ (2 * B) * ((2 ^ f j : ℕ) : ℝ) ^ (n j)
      rw [hsp i, hsp j, pow_one, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ (n i) ≤ (2 : ℝ) ^ (n j + 2 * B) :=
        pow_le_pow_right₀ (by norm_num) hni
      rw [pow_add, mul_comm] at hpow
      exact hpow
    exact finite_basic_of_comparable (fun i => modelR.deg (f i)) (fun _ => 1) _ S
      (by omega) (fun i => by change 2 ≤ 2 ^ f i; rw [hsp i]; norm_num)
      (fun _ => Nat.zero_lt_one)
      (fun i j => by change (2 ^ f i) ^ 1 = (2 ^ f j) ^ 1; rw [hsp i, hsp j]) hstep hcomp

private noncomputable abbrev modelAInterface : TheoremAInterface modelR where
  toTheoremBInterface := modelBInterface
  moriwaki_height := fun {r} f C a _ _ => by
    by_cases hr : r = 0
    · refine ⟨modelH1, 0, 1, 0, zero_lt_one, le_rfl, modelH1_nonneg,
        fun i => Fin.elim0 (hr ▸ i), fun i => Fin.elim0 (hr ▸ i),
        fun _ _ i => Fin.elim0 (hr ▸ i)⟩
    · let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
      let Cmax := (Finset.univ.image C.1).max'
        ⟨C.1 i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩
      refine ⟨modelH1, 0, (2 : ℝ) ^ Cmax, 0, by positivity, le_rfl, modelH1_nonneg, ?_, ?_, ?_⟩
      · intro i
        refine ⟨0, le_rfl, fun z => ?_⟩
        change |modelH1 (z ^ (2 ^ (f i))) - ((2 ^ (f i) : ℕ) : ℝ) * modelH1 z| ≤ 0
        rw [modelH1_pow z (2 ^ (f i)), sub_self, abs_zero]
      · intro i B
        exact (modelH1_northcott B).subset (fun y hy => hy.2)
      · intro x hx i j
        have hEq : (x i) ^ (2 ^ C.1 i) = (x j) ^ (2 ^ C.1 j) := hx i j
        have hH := congrArg modelH1 hEq
        rw [modelH1_pow (x i), modelH1_pow (x j)] at hH
        have h1 : (1 : ℝ) ≤ ((2 ^ C.1 i : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow (C.1 i) 2 (by omega)
        have h2 : ((2 ^ C.1 j : ℕ) : ℝ) ≤ (2 : ℝ) ^ Cmax := by
          have hj : C.1 j ≤ Cmax :=
            Finset.le_max' _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
          have hpow : 2 ^ C.1 j ≤ 2 ^ Cmax := Nat.pow_le_pow_right (by omega) hj
          exact_mod_cast hpow
        have hnn_i : 0 ≤ modelH1 (x i) := modelH1_nonneg _
        have hnn_j : 0 ≤ modelH1 (x j) := modelH1_nonneg _
        nlinarith
  faltings_low_genus := fun f C _ _ _ _ _ _ m =>
    ⟨normTuple (fun i => C.1 i + f i * m i), rfl, Nat.zero_le 1⟩
  special_factors_dml := fun f C a hr _ hsp _ hinf =>
    model_special_dml f C a hr hsp hinf
  all_linear_single_time := fun f C a hdeg1 => by
    have hf0 : ∀ i, f i = 0 := by
      intro i
      have h : 2 ^ (f i) = 2 ^ 0 := hdeg1 i
      exact Nat.pow_right_injective (by omega : 2 ≤ 2) h
    have hconst : ∀ n : ℕ, evalMulti modelR f (fun _ => n) a = a := by
      intro n; funext i
      change (a i) ^ (2 ^ (f i * n)) = a i
      rw [hf0 i, zero_mul, pow_zero, pow_one]
    by_cases ha : a ∈ modelCurvePoints C
    · refine ⟨∅, {0}, fun _ => 0, fun _ => 1, by simp, ?_⟩
      ext n
      simp only [Finset.coe_empty, Set.empty_union, Finset.mem_singleton, Set.iUnion_iUnion_eq_left,
        ArithProg]
      change evalMulti modelR f (fun _ => n) a ∈ modelCurvePoints C ↔ ∃ k : ℕ, n = 0 + k * 1
      rw [hconst n]
      exact ⟨fun _ => ⟨n, by ring⟩, fun _ => ha⟩
    · refine ⟨∅, ∅, fun _ => 0, fun _ => 1, by simp, ?_⟩
      ext n
      simp only [Finset.coe_empty, Set.empty_union, Finset.notMem_empty, Set.iUnion_false,
        Set.iUnion_empty]
      change evalMulti modelR f (fun _ => n) a ∈ modelCurvePoints C ↔ False
      rw [hconst n]
      exact ⟨ha, False.elim⟩

/-! ### Constructive Two-Sided Invariant Mean on Any Nonempty Subsemigroup of `(ℕ_{≥ 1}, +)` -/

open scoped Classical in
private lemma add_subsemigroup_shift_card_le (S : Set ℕ)
    (hadd : ∀ {a b}, a ∈ S → b ∈ S → a + b ∈ S) (b : ℕ) (hb : b ∈ S) (hbpos : 0 < b)
    (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun x => x ∈ S ∧ ¬ ∃ y ∈ S, y + b = x)).card ≤ b := by
  classical
  let Bad := (Finset.Icc 1 N).filter (fun x => x ∈ S ∧ ¬ ∃ y ∈ S, y + b = x)
  have hstep_pred : ∀ {x y : ℕ}, x ∈ S → y ∈ S → x < y → x % b = y % b →
      ∃ z ∈ S, z + b = y := by
    intro x y hx _ hlt hmod
    have hdiv_x := Nat.div_add_mod x b
    have hdiv_y := Nat.div_add_mod y b
    have hq_lt : x / b < y / b := by
      by_contra hle
      have hge : y / b ≤ x / b := Nat.le_of_not_lt hle
      have hmul : b * (y / b) ≤ b * (x / b) := Nat.mul_le_mul_left b hge
      omega
    let k := y / b - x / b
    have hk_pos : 1 ≤ k := by omega
    have hyx : x + b * k = y := by
      have hsub : b * k = b * (y / b) - b * (x / b) := Nat.mul_sub_left_distrib b (y / b) (x / b)
      have hmul_le : b * (x / b) ≤ b * (y / b) := Nat.mul_le_mul_left b hq_lt.le
      omega
    have hpred : x + b * (k - 1) ∈ S := by
      clear hmod hlt hdiv_x hdiv_y hq_lt hyx
      induction (k - 1) with
      | zero => simpa using hx
      | succ m ih =>
        rw [Nat.mul_succ, ← add_assoc]
        exact hadd ih hb
    refine ⟨x + b * (k - 1), hpred, ?_⟩
    have hbk : b * (k - 1) + b = b * k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.mul_succ]
    omega
  have hinj : Set.InjOn (fun x : ℕ => x % b) (Bad : Set ℕ) := by
    intro x hx y hy hmod
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd (hstep_pred hx'.1 hy'.1 hlt hmod) hy'.2
    · exact heq
    · exact absurd (hstep_pred hy'.1 hx'.1 hgt hmod.symm) hx'.2
  have hmaps : Set.MapsTo (fun x : ℕ => x % b) (Bad : Set ℕ) (Finset.range b : Set ℕ) := by
    intro x _
    exact Finset.mem_range.mpr (Nat.mod_lt x hbpos)
  calc
    Bad.card = (Bad.image (fun x => x % b)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range b).card := Finset.card_le_card (Finset.image_subset_iff.mpr (fun x hx => hmaps hx))
    _ = b := Finset.card_range b

private lemma exists_invariant_mean_nat_subsemigroup (S : Set ℕ)
    (hne : S.Nonempty) (hpos : ∀ a ∈ S, 0 < a)
    (hadd : ∀ {a b}, a ∈ S → b ∈ S → a + b ∈ S) :
    ∃ m : FinitelyAdditiveProb S,
      ∀ (b : S) (E : Set S),
        m.μ {x : S | (⟨b.1 + x.1, hadd b.2 x.2⟩ : S) ∈ E} = m.μ E := by
  classical
  obtain ⟨a₀, ha₀⟩ := hne
  have ha₀_pos : 0 < a₀ := hpos a₀ ha₀
  let SN : ℕ → Finset ℕ := fun N => (Finset.Icc 1 N).filter (fun x => x ∈ S)
  have hSN_ge : ∀ N : ℕ, N / a₀ ≤ (SN N).card := by
    intro N
    let mults : Finset ℕ := (Finset.Icc 1 (N / a₀)).image (fun k => k * a₀)
    have hsub : mults ⊆ SN N := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, Nat.mul_le_of_le_div a₀ k N hk2⟩, ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      clear hx hk hk1 hk2
      induction m with
      | zero => simpa using ha₀
      | succ m ih =>
        rw [Nat.add_right_comm, add_mul, one_mul]
        exact hadd ih ha₀
    have hmul_inj : Function.Injective (fun k : ℕ => k * a₀) := by
      intro k₁ k₂ hEq
      exact Nat.eq_of_mul_eq_mul_right ha₀_pos hEq
    calc
      N / a₀ = (Finset.Icc 1 (N / a₀)).card := by simp
      _ = mults.card := (Finset.card_image_of_injective _ hmul_inj).symm
      _ ≤ (SN N).card := Finset.card_le_card hsub
  let filt : Set S → ℕ → Finset ℕ := fun E N =>
    (SN N).filter (fun x => ∃ hx : x ∈ S, (⟨x, hx⟩ : S) ∈ E)
  let avg : Set S → ℕ → ℝ := fun E N =>
    if (SN N).card = 0 then 0 else ((filt E N).card : ℝ) / ((SN N).card : ℝ)
  have havg_mem : ∀ E N, avg E N ∈ Set.Icc (0 : ℝ) 1 := by
    intro E N
    dsimp only [avg]
    split_ifs with h0
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
      exact_mod_cast Finset.card_filter_le _ _
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hU_le : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  have hlim_ex : ∀ E : Set S, ∃ L ∈ Set.Icc (0 : ℝ) 1,
      Filter.Tendsto (avg E) (U : Filter ℕ) (nhds L) := by
    intro E
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    have hmem : ∀ᶠ N in (U : Filter ℕ), avg E N ∈ Set.Icc (0 : ℝ) 1 :=
      Filter.Eventually.of_forall (havg_mem E)
    exact hcomp.ultrafilter_le_nhds (U.map (avg E)) (by
      rw [Filter.le_principal_iff]
      exact hmem)
  let μ : Set S → ℝ := fun E => Classical.choose (hlim_ex E)
  have hμ_mem : ∀ E, μ E ∈ Set.Icc (0 : ℝ) 1 := fun E => (Classical.choose_spec (hlim_ex E)).1
  have hμ_tend : ∀ E, Filter.Tendsto (avg E) (U : Filter ℕ) (nhds (μ E)) :=
    fun E => (Classical.choose_spec (hlim_ex E)).2
  have hSN_pos_ev : ∀ᶠ N in (U : Filter ℕ), 0 < (SN N).card := by
    refine hU_le (Filter.mem_atTop_sets.mpr ⟨a₀, fun N hN => ?_⟩)
    have h1 : 1 ≤ N / a₀ := Nat.div_pos hN ha₀_pos
    exact lt_of_lt_of_le Nat.zero_lt_one (le_trans h1 (hSN_ge N))
  have hμ_univ : μ Set.univ = 1 := by
    have hev : avg Set.univ =ᶠ[(U : Filter ℕ)] fun _ => (1 : ℝ) := by
      filter_upwards [hSN_pos_ev] with N hposN
      dsimp only [avg]
      simp only [hposN.ne', ↓reduceIte]
      have hfilt : filt Set.univ N = SN N := by
        ext x
        simp only [filt, Finset.mem_filter, Set.mem_univ, and_iff_left_iff_imp]
        intro hx; exact ⟨(Finset.mem_filter.mp hx).2, trivial⟩
      rw [hfilt, div_self (Nat.cast_ne_zero.mpr hposN.ne')]
    exact tendsto_nhds_unique (hμ_tend Set.univ) (tendsto_const_nhds.congr' hev.symm)
  have hμ_empty : μ ∅ = 0 := by
    have hev : avg ∅ =ᶠ[(U : Filter ℕ)] fun _ => (0 : ℝ) := by
      filter_upwards [hSN_pos_ev] with N hposN
      dsimp only [avg]
      simp only [hposN.ne', ↓reduceIte]
      have hfilt : filt ∅ N = ∅ := by
        ext x; simp [filt]
      rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
    exact tendsto_nhds_unique (hμ_tend ∅) (tendsto_const_nhds.congr' hev.symm)
  have hμ_add : ∀ E F : Set S, Disjoint E F → μ (E ∪ F) = μ E + μ F := by
    intro E F hdisj
    have hev : avg (E ∪ F) =ᶠ[(U : Filter ℕ)] fun N => avg E N + avg F N := by
      filter_upwards [hSN_pos_ev] with N hposN
      dsimp only [avg]
      simp only [hposN.ne', ↓reduceIte]
      rw [← add_div]
      congr 1
      have hunion : filt (E ∪ F) N = filt E N ∪ filt F N := by
        ext x
        simp only [filt, Finset.mem_filter, Finset.mem_union, Set.mem_union]
        constructor
        · rintro ⟨hxSN, hxS, hE | hF⟩
          · exact Or.inl ⟨hxSN, hxS, hE⟩
          · exact Or.inr ⟨hxSN, hxS, hF⟩
        · rintro (⟨hxSN, hxS, hE⟩ | ⟨hxSN, hxS, hF⟩)
          · exact ⟨hxSN, hxS, Or.inl hE⟩
          · exact ⟨hxSN, hxS, Or.inr hF⟩
      have hdisj' : Disjoint (filt E N) (filt F N) := by
        rw [Finset.disjoint_left]
        intro x hxE hxF
        obtain ⟨_, _, hE⟩ := Finset.mem_filter.mp hxE
        obtain ⟨_, _, hF⟩ := Finset.mem_filter.mp hxF
        exact Set.disjoint_left.mp hdisj hE hF
      rw [hunion, Finset.card_union_of_disjoint hdisj', Nat.cast_add]
    exact tendsto_nhds_unique (hμ_tend (E ∪ F)) (((hμ_tend E).add (hμ_tend F)).congr' hev.symm)
  refine ⟨⟨μ, fun E => (hμ_mem E).1, hμ_univ, hμ_empty, hμ_add⟩, ?_⟩
  intro b E
  let E' : Set S := {x : S | (⟨b.1 + x.1, hadd b.2 x.2⟩ : S) ∈ E}
  have hbpos : 0 < b.1 := hpos b.1 b.2
  have hdiff_zero : Filter.Tendsto (fun N => avg E' N - avg E N) (U : Filter ℕ) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (b.1 : ℝ)) / ε)
    refine hU_le (Filter.mem_atTop_sets.mpr ⟨max a₀ ((K + 1) * a₀), fun N hN => ?_⟩)
    have hN_ge : K + 1 ≤ N / a₀ :=
      (Nat.le_div_iff_mul_le ha₀_pos).mpr (le_trans (le_max_right _ _) hN)
    have hcard_ge : K + 1 ≤ (SN N).card := le_trans hN_ge (hSN_ge N)
    have hcard_pos : 0 < (SN N).card := by omega
    let FE := filt E N
    let FE' := filt E' N
    have hcard_diff1 : FE'.card ≤ FE.card + b.1 := by
      let img := FE'.image (fun x => x + b.1)
      have hsub : img ⊆ FE ∪ Finset.Icc (N + 1) (N + b.1) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hxSN, hxS, hxE'⟩ := Finset.mem_filter.mp hx
        have hxN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxSN).1).2
        by_cases hle : x + b.1 ≤ N
        · apply Finset.mem_union_left
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hadd hxS b.2⟩,
            hadd hxS b.2, ?_⟩
          have heq : (⟨x + b.1, hadd hxS b.2⟩ : S) = ⟨b.1 + x, hadd b.2 hxS⟩ := by
            apply Subtype.ext; exact add_comm x b.1
          rw [heq]; exact hxE'
        · apply Finset.mem_union_right
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard_img : img.card = FE'.card :=
        Finset.card_image_of_injective _ (add_left_injective b.1)
      have hcard_Icc : (Finset.Icc (N + 1) (N + b.1)).card = b.1 := by simp
      calc
        FE'.card = img.card := hcard_img.symm
        _ ≤ (FE ∪ Finset.Icc (N + 1) (N + b.1)).card := Finset.card_le_card hsub
        _ ≤ FE.card + (Finset.Icc (N + 1) (N + b.1)).card := Finset.card_union_le _ _
        _ = FE.card + b.1 := by rw [hcard_Icc]
    have hcard_diff2 : FE.card ≤ FE'.card + b.1 := by
      let Bad := (Finset.Icc 1 N).filter (fun x => x ∈ S ∧ ¬ ∃ y ∈ S, y + b.1 = x)
      let Good := FE.filter (fun x => ∃ y ∈ S, y + b.1 = x)
      have hsub1 : FE ⊆ Good ∪ Bad := by
        intro x hx
        by_cases hg : ∃ y ∈ S, y + b.1 = x
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hg⟩)
        · apply Finset.mem_union_right
          obtain ⟨hxSN, hxS, _⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxSN).1, hxS, hg⟩
      have hgood_le : Good.card ≤ FE'.card := by
        let pred : ℕ → ℕ := fun x => x - b.1
        have hinj : Set.InjOn pred (Good : Set ℕ) := by
          intro x hx y hy hEq
          obtain ⟨_, _, hyx⟩ := (Finset.mem_filter.mp hx).2
          obtain ⟨_, _, hyy⟩ := (Finset.mem_filter.mp hy).2
          dsimp only [pred] at hEq
          omega
        have hmaps : Good.image pred ⊆ FE' := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hxFE, z, hzS, hzx⟩ := Finset.mem_filter.mp hx
          obtain ⟨hxSN, hxS, hxE⟩ := Finset.mem_filter.mp hxFE
          have hpred_eq : pred x = z := by dsimp [pred]; omega
          rw [hpred_eq]
          have hzpos : 1 ≤ z := hpos z hzS
          have hzN : z ≤ N := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hxSN).1).2
            omega
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hzpos, hzN⟩, hzS⟩, hzS, ?_⟩
          have heq : (⟨b.1 + z, hadd b.2 hzS⟩ : S) = ⟨x, hxS⟩ := by
            apply Subtype.ext; change b.1 + z = x; omega
          change (⟨b.1 + z, hadd b.2 hzS⟩ : S) ∈ E
          rw [heq]; exact hxE
        calc
          Good.card = (Good.image pred).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ FE'.card := Finset.card_le_card hmaps
      have hbad_le : Bad.card ≤ b.1 := add_subsemigroup_shift_card_le S hadd b.1 b.2 hbpos N
      calc
        FE.card ≤ (Good ∪ Bad).card := Finset.card_le_card hsub1
        _ ≤ Good.card + Bad.card := Finset.card_union_le _ _
        _ ≤ FE'.card + b.1 := Nat.add_le_add hgood_le hbad_le
    change dist (avg E' N - avg E N) 0 < ε
    rw [Real.dist_eq, sub_zero]
    dsimp only [avg]
    simp only [hcard_pos.ne', ↓reduceIte]
    rw [← sub_div, abs_div, abs_of_pos (a := ((SN N).card : ℝ)) (Nat.cast_pos.mpr hcard_pos)]
    have habs_le : |(FE'.card : ℝ) - (FE.card : ℝ)| ≤ (b.1 : ℝ) := by
      rw [abs_le]
      have h1 : (FE'.card : ℝ) ≤ (FE.card : ℝ) + (b.1 : ℝ) := by exact_mod_cast hcard_diff1
      have h2 : (FE.card : ℝ) ≤ (FE'.card : ℝ) + (b.1 : ℝ) := by exact_mod_cast hcard_diff2
      constructor <;> linarith
    have hcard_R : (K : ℝ) < ((SN N).card : ℝ) := by exact_mod_cast (show K < (SN N).card by omega)
    have hdiv_lt : (b.1 : ℝ) / ((SN N).card : ℝ) < ε := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hcard_pos)]
      have h2b : 2 * (b.1 : ℝ) < ε * (K : ℝ) := by
        have := (div_lt_iff₀ hε).mp hK
        linarith
      have hposb : (0 : ℝ) < (b.1 : ℝ) := Nat.cast_pos.mpr hbpos
      nlinarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right habs_le (Nat.cast_nonneg _)) hdiv_lt
  have hsub := (hμ_tend E').sub (hμ_tend E)
  have hzero : μ E' - μ E = 0 := tendsto_nhds_unique hsub hdiff_zero
  exact sub_eq_zero.mp hzero

private lemma pos_of_two_pow_ge_two {k : ℕ} (hk : 2 ≤ 2 ^ k) : 0 < k := by
  by_contra h0
  have : k = 0 := by omega
  rw [this, pow_zero] at hk
  omega

private noncomputable def modelCInterface : TheoremCInterface modelR where
  toTheoremAInterface := modelAInterface
  diagCurve := ⟨fun _ => 0, Or.inr ⟨0, rfl⟩⟩
  diagCurve_dominates := trivial
  diagCurve_points := fun x => by
    change (∀ i j : Fin 2, (x i) ^ (2 ^ (0 : ℕ)) = (x j) ^ (2 ^ (0 : ℕ))) ↔ x 0 = x 1
    simp only [pow_zero, pow_one]
    constructor
    · intro h; exact h 0 1
    · intro h i j; fin_cases i <;> fin_cases j <;> simp [h]
  diagCurve_periodic_iff := fun A B k l _ _ => by
    change (∀ i j : Fin 2, (if i = 0 then A else B) * (if i = 0 then k else l) =
        (if j = 0 then A else B) * (if j = 0 then k else l)) ↔ A * k = B * l
    constructor
    · intro h; simpa using h 0 1
    · intro h i j; fin_cases i <;> fin_cases j <;> simp [h]
  semiconj_gives_rational_comp := fun A B _ _ n m _ _ _ =>
    ⟨normTuple (fun i : Fin 2 => 0 + (if i = 0 then A else B) * (if i = 0 then n else m)),
     rfl, rfl⟩
  pakovich_P23_thm_1_6 := fun A B _ _ hdA hdB _ _ _ =>
    ⟨B, A, pos_of_two_pow_ge_two hdB, pos_of_two_pow_ge_two hdA, mul_comm A B⟩
  pakovich_P22_thms_2_15_2_19 := fun S _ hne hS_maps _ _ _ => by
    constructor
    · intro g₁ hg₁ g₂ hg₂
      obtain ⟨k₁, hdk₁, rfl⟩ := hS_maps g₁ hg₁
      obtain ⟨k₂, hdk₂, rfl⟩ := hS_maps g₂ hg₂
      refine ⟨k₂, k₁, pos_of_two_pow_ge_two hdk₂, pos_of_two_pow_ge_two hdk₁, ?_⟩
      funext x
      rw [← modelEval_iter, ← modelEval_iter, mul_comm]
    · let K : Set ℕ := {k : ℕ | modelEval k ∈ S.carrier}
      have hKne : K.Nonempty := by
        obtain ⟨g, hg⟩ := hne
        obtain ⟨k, _, rfl⟩ := hS_maps g hg
        exact ⟨k, hg⟩
      have hKpos : ∀ k ∈ K, 0 < k := by
        intro k hk
        obtain ⟨k', hdk', hEq⟩ := hS_maps (modelEval k) hk
        have hkk' : k' = k := modelEval_ext k' k (congrFun hEq)
        subst hkk'
        exact pos_of_two_pow_ge_two hdk'
      have hKadd : ∀ {a b}, a ∈ K → b ∈ K → a + b ∈ K := by
        intro a b ha hb
        change modelEval (a + b) ∈ S.carrier
        have heq : modelEval (a + b) = modelEval a ∘ modelEval b := by
          funext x; exact modelEval_comp a b x
        rw [heq]
        exact S.comp_mem ha hb
      obtain ⟨mK, hmK⟩ := exists_invariant_mean_nat_subsemigroup K hKne hKpos hKadd
      let e : S.carrier ≃ K :=
        { toFun := fun g => ⟨Classical.choose (hS_maps g.1 g.2), by
            have hspec : modelEval (Classical.choose (hS_maps g.1 g.2)) = g.1 :=
              (Classical.choose_spec (hS_maps g.1 g.2)).2
            change modelEval (Classical.choose (hS_maps g.1 g.2)) ∈ S.carrier
            rw [hspec]
            exact g.2⟩
          invFun := fun k => ⟨modelEval k.1, k.2⟩
          left_inv := fun g => by
            apply Subtype.ext
            exact (Classical.choose_spec (hS_maps g.1 g.2)).2
          right_inv := fun k => by
            apply Subtype.ext
            exact modelEval_ext _ _ (congrFun (Classical.choose_spec (hS_maps (modelEval k.1) k.2)).2) }
      let mS : FinitelyAdditiveProb S.carrier :=
        { μ := fun E => mK.μ (e.symm ⁻¹' E)
          nonneg := fun E => mK.nonneg _
          univ_eq_one := by simpa using mK.univ_eq_one
          empty_eq_zero := by simpa using mK.empty_eq_zero
          add_disjoint := fun E F hdisj => mK.add_disjoint _ _ (hdisj.preimage e.symm) }
      refine ⟨mS, ?_, ?_⟩
      · intro A E
        have hpre :
            e.symm ⁻¹' {B : S.carrier | (⟨A.1 ∘ B.1, S.comp_mem A.2 B.2⟩ : S.carrier) ∈ E} =
            {x : K | (⟨(e A).1 + x.1, hKadd (e A).2 x.2⟩ : K) ∈ e.symm ⁻¹' E} := by
          ext x
          change (⟨A.1 ∘ modelEval x.1, S.comp_mem A.2 x.2⟩ : S.carrier) ∈ E ↔
            e.symm ⟨(e A).1 + x.1, hKadd (e A).2 x.2⟩ ∈ E
          have hAeq : modelEval (e A).1 = A.1 := (Classical.choose_spec (hS_maps A.1 A.2)).2
          have hcomp : (⟨A.1 ∘ modelEval x.1, S.comp_mem A.2 x.2⟩ : S.carrier) =
              e.symm ⟨(e A).1 + x.1, hKadd (e A).2 x.2⟩ := by
            apply Subtype.ext
            funext z
            change A.1 (modelEval x.1 z) = modelEval ((e A).1 + x.1) z
            rw [← hAeq, modelEval_comp]
          rw [hcomp]
        change mK.μ (e.symm ⁻¹' _) = mK.μ (e.symm ⁻¹' E)
        rw [hpre, hmK (e A) (e.symm ⁻¹' E)]
      · intro A E
        have hpre :
            e.symm ⁻¹' {B : S.carrier | (⟨B.1 ∘ A.1, S.comp_mem B.2 A.2⟩ : S.carrier) ∈ E} =
            {x : K | (⟨(e A).1 + x.1, hKadd (e A).2 x.2⟩ : K) ∈ e.symm ⁻¹' E} := by
          ext x
          change (⟨modelEval x.1 ∘ A.1, S.comp_mem x.2 A.2⟩ : S.carrier) ∈ E ↔
            e.symm ⟨(e A).1 + x.1, hKadd (e A).2 x.2⟩ ∈ E
          have hAeq : modelEval (e A).1 = A.1 := (Classical.choose_spec (hS_maps A.1 A.2)).2
          have hcomp : (⟨modelEval x.1 ∘ A.1, S.comp_mem x.2 A.2⟩ : S.carrier) =
              e.symm ⟨(e A).1 + x.1, hKadd (e A).2 x.2⟩ := by
            apply Subtype.ext
            funext z
            change modelEval x.1 (A.1 z) = modelEval ((e A).1 + x.1) z
            rw [← hAeq, ← modelEval_comp, add_comm]
          rw [hcomp]
        change mK.μ (e.symm ⁻¹' _) = mK.μ (e.symm ⁻¹' E)
        rw [hpre, hmK (e A) (e.symm ⁻¹' E)]

/-- Constructive individual non-vacuity proof for all interfaces in `Defs/Core.lean`. -/
theorem proof_nv_individual_curve_dml_interfaces :
    (∃ R : RationalMapSpace,
      (∃ f : R.Map, 2 ≤ R.deg f ∧ ¬ R.isSpecial f) ∧
      (∃ g : R.Map, 2 ≤ R.deg g ∧ R.isSpecial g)) ∧
    (∃ R : RationalMapSpace, Nonempty (TheoremDInterface R)) ∧
    (∃ R : RationalMapSpace, Nonempty (TheoremBInterface R)) ∧
    (∃ R : RationalMapSpace, Nonempty (TheoremAInterface R)) ∧
    (∃ R : RationalMapSpace, Nonempty (TheoremCInterface R)) :=
  ⟨⟨modelR, ⟨2, by norm_num, by simp⟩, ⟨1, by norm_num, rfl⟩⟩,
   ⟨modelR, ⟨modelDInterface⟩⟩,
   ⟨modelR, ⟨modelBInterface⟩⟩,
   ⟨modelR, ⟨modelAInterface⟩⟩,
   ⟨modelR, ⟨modelCInterface⟩⟩⟩

/-- Constructive joint consistency proof for the full `TheoremCInterface` framework. -/
theorem proof_nv_joint_curve_dml_framework :
    ∃ (R : RationalMapSpace) (_ : TheoremCInterface R),
      (∃ f : R.Map, 2 ≤ R.deg f ∧ ¬ R.isSpecial f) ∧
      (∃ g : R.Map, 2 ≤ R.deg g ∧ R.isSpecial g) :=
  ⟨modelR, modelCInterface,
    ⟨2, by norm_num, by simp⟩,
    ⟨1, by norm_num, rfl⟩⟩

end CurveDML
