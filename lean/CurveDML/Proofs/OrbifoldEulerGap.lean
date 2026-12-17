-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import Mathlib.Data.Fintype.EquivFin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Data.Multiset.Sort
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The gap for negative orbifold Euler characteristics

We list the weights at the marked points only. A zero weight denotes infinity,
so that its reciprocal contributes zero. The ordering of the list is immaterial.
-/

namespace CurveDML.Orbifold

private theorem next_bound {m k : ℕ} (hk : 0 < k)
    (h : (m : ℚ)⁻¹ < (k : ℚ)⁻¹) :
    (m : ℚ)⁻¹ ≤ ((k + 1 : ℕ) : ℚ)⁻¹ := by
  by_cases hm : m = 0
  · subst m
    rw [Nat.cast_zero, inv_zero]
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  have hkm : k < m := by
    by_contra! hle
    exact h.not_ge (inv_anti₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) (Nat.cast_le.mpr hle))
  exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hkm)

private theorem at_most_half {m : ℕ} (hm : m ≠ 1) : (m : ℚ)⁻¹ ≤ 1 / 2 := by
  by_cases h : m = 0
  · subst m
    norm_num
  have h2 : (2 : ℚ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℚ) < 2) h2

private theorem drop_one (m k : ℕ) (hk : 0 < k) (h : (m : ℚ)⁻¹ < 1 / (k : ℚ)) :
    (m : ℚ)⁻¹ ≤ 1 / ((k : ℚ) + 1) := by
  simpa only [Nat.cast_add, Nat.cast_one, one_div] using
    next_bound hk (show (m : ℚ)⁻¹ < (k : ℚ)⁻¹ by simpa only [one_div] using h)

private theorem pair_gap (b c : ℕ)
    (hs : (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1 / 2) :
    (b : ℚ)⁻¹ + (c : ℚ)⁻¹ ≤ 1 / 2 - 1 / 42 := by
  have hb3 := drop_one b 2 (by decide) (by
    norm_num
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℚ) c)])
  have hc3 := drop_one c 2 (by decide) (by
    norm_num
    linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℚ) b)])
  norm_num at hb3 hc3
  by_cases hb' : (b : ℚ)⁻¹ = 1 / 3
  · have hc7 := drop_one c 6 (by decide) (by norm_num; linarith)
    norm_num at hc7
    linarith
  by_cases hc' : (c : ℚ)⁻¹ = 1 / 3
  · have hb7 := drop_one b 6 (by decide) (by norm_num; linarith)
    norm_num at hb7
    linarith
  have hb4 := drop_one b 3 (by decide) (by norm_num; exact lt_of_le_of_ne hb3 hb')
  have hc4 := drop_one c 3 (by decide) (by norm_num; exact lt_of_le_of_ne hc3 hc')
  norm_num at hb4 hc4
  by_cases hb'' : (b : ℚ)⁻¹ = 1 / 4
  · have hc5 := drop_one c 4 (by decide) (by norm_num; linarith)
    norm_num at hc5
    linarith
  have hb5 := drop_one b 4 (by decide) (by norm_num; exact lt_of_le_of_ne hb4 hb'')
  norm_num at hb5
  linarith

private theorem triple_gap (a b c : ℕ)
    (ha : (a : ℚ)⁻¹ ≤ 1 / 2) (hb : (b : ℚ)⁻¹ ≤ 1 / 2) (hc : (c : ℚ)⁻¹ ≤ 1 / 2)
    (hs : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1) :
    (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ ≤ 1 - 1 / 42 := by
  rcases ha.eq_or_lt with he | hlt
  · linarith [pair_gap b c (by linarith)]
  rcases hb.eq_or_lt with he | hlt'
  · linarith [pair_gap a c (by linarith)]
  rcases hc.eq_or_lt with he | hlt''
  · linarith [pair_gap a b (by linarith)]
  have ha3 := drop_one a 2 (by decide) (by simpa using hlt)
  have hb3 := drop_one b 2 (by decide) (by simpa using hlt')
  have hc3 := drop_one c 2 (by decide) (by simpa using hlt'')
  norm_num at ha3 hb3 hc3
  rcases ha3.eq_or_lt with he | h
  · rcases hb3.eq_or_lt with he' | h'
    · have hc4 := drop_one c 3 (by decide) (by norm_num; linarith)
      norm_num at hc4
      linarith
    · have hb4 := drop_one b 3 (by decide) (by simpa using h')
      norm_num at hb4
      linarith
  · have ha4 := drop_one a 3 (by decide) (by simpa using h)
    norm_num at ha4
    linarith

private theorem defect_lower (ws : List ℕ) (hw : 1 ∉ ws) :
    (ws.length : ℚ) / 2 ≤ (ws.map (fun m : ℕ => 1 - (m : ℚ)⁻¹)).sum := by
  induction ws with
  | nil => simp
  | cons m ws ih =>
    have hm := at_most_half (m := m) (by rintro rfl; simp at hw)
    have ht := ih (by exact fun h => hw (List.mem_cons_of_mem m h))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

private theorem four_gap (a b c d : ℕ)
    (ha : (a : ℚ)⁻¹ ≤ 1 / 2) (hb : (b : ℚ)⁻¹ ≤ 1 / 2)
    (hc : (c : ℚ)⁻¹ ≤ 1 / 2) (hd : (d : ℚ)⁻¹ ≤ 1 / 2)
    (hs : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ < 2) :
    (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ + (d : ℚ)⁻¹ ≤ 2 - 1 / 6 := by
  have step (m : ℕ) (h : (m : ℚ)⁻¹ < 1 / 2) : (m : ℚ)⁻¹ ≤ 1 / 3 := by
    have hm := drop_one m 2 (by decide) (by simpa using h)
    norm_num at hm
    exact hm
  rcases ha.eq_or_lt with he | h
  · rcases hb.eq_or_lt with he' | h'
    · rcases hc.eq_or_lt with he'' | h''
      · linarith [step d (by linarith)]
      · linarith [step c h'']
    · linarith [step b h']
  · linarith [step a h]

/-- A sphere with finitely many marked points of integral weight at least two
or infinite weight (encoded by zero) has no characteristic in (-1/42,0). -/
private theorem negative_gap (ws : List ℕ) (hw : 1 ∉ ws)
    (hneg : 2 - (ws.map (fun m : ℕ => 1 - (m : ℚ)⁻¹)).sum < 0) :
    2 - (ws.map (fun m : ℕ => 1 - (m : ℚ)⁻¹)).sum ≤ -(1 / 42) := by
  have big := defect_lower ws hw
  have nn (m : ℕ) : 0 ≤ (m : ℚ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  match ws with
  | [] => norm_num at hneg
  | [a] => simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hneg
           linarith [nn a]
  | [a,b] => simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hneg
             linarith [nn a, nn b]
  | [a,b,c] =>
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hneg ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    linarith [triple_gap a b c (at_most_half (Ne.symm hw.1))
      (at_most_half (Ne.symm hw.2.1)) (at_most_half (Ne.symm hw.2.2)) (by linarith)]
  | [a,b,c,d] =>
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hneg ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
    linarith [four_gap a b c d (at_most_half (Ne.symm hw.1))
      (at_most_half (Ne.symm hw.2.1)) (at_most_half (Ne.symm hw.2.2.1))
      (at_most_half (Ne.symm hw.2.2.2)) (by linarith)]
  | a :: b :: c :: d :: e :: tail =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at big
    linarith [Nat.cast_nonneg (α := ℚ) tail.length]

/-- The characteristic identity and a defect of at least three bound the
degree explicitly, precluding an unbounded sequence with bounded defect. -/
private theorem degree_bound (ws : List ℕ) (hw : 1 ∉ ws) (D δ : ℚ)
    (hD : 0 < D) (hδ : 3 ≤ δ)
    (hrh : 2 = D * (2 - (ws.map (fun m : ℕ => 1 - (m : ℚ)⁻¹)).sum) + δ) :
    D ≤ 42 * (δ - 2) := by
  have hneg : 2 - (ws.map (fun m : ℕ => 1 - (m : ℚ)⁻¹)).sum < 0 := by
    by_contra! h
    linarith [mul_nonneg hD.le h]
  linarith [mul_le_mul_of_nonneg_left (negative_gap ws hw hneg) hD.le]

private def code : OrbWeight → ℕ
  | .fin n => n
  | .infty => 0

private def weights (W : Multiset OrbWeight) : List ℕ :=
  (W.map code).sort (· ≤ ·)

private theorem no_one (W : Multiset OrbWeight) (hw : ∀ w ∈ W, w.IsMarked) :
    1 ∉ weights W := by
  intro h
  obtain ⟨w,hw',he⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp h)
  specialize hw w hw'
  cases w <;> simp [code, OrbWeight.IsMarked] at hw he
  omega

private theorem euler_eq (W : Multiset OrbWeight) :
    orbEuler W = 2 - ((weights W).map (fun m : ℕ => 1 - (m : ℚ)⁻¹)).sum := by
  let f : ℕ → ℚ := fun m => 1 - (m : ℚ)⁻¹
  have eq : W.map (fun w => 1 - w.invQ) = (W.map code).map f := by
    rw [Multiset.map_map]
    apply Multiset.map_congr rfl
    intro w _
    cases w with
    | infty => simp [f, code, OrbWeight.invQ]
    | fin m =>
      by_cases hm : m = 0 <;> simp [f, code, OrbWeight.invQ, hm, one_div]
  have sort_eq : (↑(weights W) : Multiset ℕ) = W.map code := Multiset.sort_eq _ _
  unfold orbEuler
  rw [eq, ← sort_eq, Multiset.map_coe, Multiset.sum_coe]

/-- The universal sharp bound for a negative characteristic, without
an ordering hypothesis or a restriction on the number of marked points. -/
public theorem gap (W : Multiset OrbWeight) (hw : ∀ w ∈ W, w.IsMarked)
    (hneg : orbEuler W < 0) : orbEuler W ≤ -(1 / 42) := by
  rw [euler_eq] at hneg ⊢
  exact negative_gap _ (no_one W hw) hneg

/-- Combining the Hurwitz identity and the gap gives an explicit degree bound. -/
public theorem block_bound (W : Multiset OrbWeight) (hw : ∀ w ∈ W, w.IsMarked)
    (D : ℕ) (δ : ℚ) (hD : 0 < D) (hδ : 3 ≤ δ)
    (hrh : 2 = (D : ℚ) * orbEuler W + δ) : (D : ℚ) ≤ 42 * (δ - 2) := by
  rw [euler_eq] at hrh
  exact degree_bound _ (no_one W hw) _ _ (Nat.cast_pos.mpr hD) hδ hrh

private theorem of_reciprocal {n m : ℕ} (h : (n : ℚ)⁻¹ = (m : ℚ)⁻¹) :
    n = m := Nat.cast_inj.mp (inv_inj.mp h)

private theorem flat_triple {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (he : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ = 1) :
    (a = 2 ∧ b = 3 ∧ c = 6) ∨ (a = 2 ∧ b = 4 ∧ c = 4) ∨
    (a = 3 ∧ b = 3 ∧ c = 3) := by
  have hba : (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hab)
  have hcb : (c : ℚ)⁻¹ ≤ (b : ℚ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hbc)
  have ha' : a ≤ 3 := by
    by_contra! h
    have h4 : (a : ℚ)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num)
      (by exact_mod_cast (show 4 ≤ a by omega))
    linarith
  rcases (show a = 2 ∨ a = 3 by omega) with rfl | rfl
  · have hb : 3 ≤ b := by
      have hc : 0 < (c : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
      by_contra! h
      have : b = 2 := by omega
      subst b
      norm_num at he
      linarith
    have hb' : b ≤ 4 := by
      by_contra! h
      have h5 : (b : ℚ)⁻¹ ≤ 5⁻¹ := inv_anti₀ (by norm_num)
        (by exact_mod_cast (show 5 ≤ b by omega))
      norm_num at he
      linarith
    rcases (show b = 3 ∨ b = 4 by omega) with rfl | rfl
    · exact Or.inl ⟨rfl, rfl, of_reciprocal (by norm_num at he ⊢; linarith)⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, of_reciprocal (by norm_num at he ⊢; linarith)⟩)
  · norm_num at he hba
    exact Or.inr (Or.inr ⟨rfl, of_reciprocal (by norm_num; linarith),
      of_reciprocal (by norm_num; linarith)⟩)

private theorem flat_list (ws : List ℕ) (hw : ∀ m ∈ ws, 2 ≤ m)
    (hord : ws.Pairwise (· ≤ ·))
    (he : 2 - (ws.map (fun m : ℕ => 1 - (m : ℚ)⁻¹)).sum = 0) :
    ws = [2,2,2,2] ∨ ws = [2,3,6] ∨ ws = [2,4,4] ∨ ws = [3,3,3] := by
  have big := defect_lower ws (by intro h; have := hw 1 h; omega)
  have hp (m : ℕ) (hm : m ∈ ws) : 0 < (m : ℚ)⁻¹ ∧ (m : ℚ)⁻¹ ≤ 1/2 := by
    specialize hw m hm
    exact ⟨inv_pos.mpr (Nat.cast_pos.mpr (by omega)), at_most_half (by omega)⟩
  match ws with
  | [] => norm_num at he
  | [a] =>
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at he
    linarith [(hp a (by simp)).1]
  | [a,b] =>
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at he
    linarith [(hp a (by simp)).1, (hp b (by simp)).1]
  | [a,b,c] =>
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at he
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hord
    right
    rcases flat_triple (hw a (by simp)) hord.1.1 hord.2.1 (by linarith) with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> simp
  | [a,b,c,d] =>
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at he
    have ha := (hp a (by simp)).2
    have hb := (hp b (by simp)).2
    have hc := (hp c (by simp)).2
    have hd := (hp d (by simp)).2
    have ea : a = 2 := of_reciprocal (by norm_num; linarith)
    have eb : b = 2 := of_reciprocal (by norm_num; linarith)
    have ec : c = 2 := of_reciprocal (by norm_num; linarith)
    have ed : d = 2 := of_reciprocal (by norm_num; linarith)
    exact Or.inl (by rw [ea, eb, ec, ed])
  | a :: b :: c :: d :: e :: tail =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at big
    linarith [Nat.cast_nonneg (α := ℚ) tail.length]

/-- The finite parabolic cases have precisely the four Euclidean signatures. -/
public theorem parabolic (W : Multiset OrbWeight) (hw : ∀ w ∈ W, w.IsMarked)
    (hf : ∀ w ∈ W, w ≠ OrbWeight.infty) (he : orbEuler W = 0) :
    IsParabolicFiniteSignature W := by
  rw [euler_eq] at he
  have hmin : ∀ m ∈ weights W, 2 ≤ m := by
    intro m hm
    obtain ⟨w, hw', rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hm)
    cases w with
    | infty => exact (hf _ hw' rfl).elim
    | fin n => exact hw _ hw'
  have hback : Multiset.map OrbWeight.fin (↑(weights W) : Multiset ℕ) = W := by
    rw [show (↑(weights W) : Multiset ℕ) = W.map code from Multiset.sort_eq _ _,
      Multiset.map_map]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id' W)
    intro w hm
    cases w with
    | infty => exact (hf _ hm rfl).elim
    | fin n => rfl
  rcases flat_list (weights W) hmin (Multiset.pairwise_sort _ _) he with h|h|h|h <;>
    rw [← hback, h] <;> unfold IsParabolicFiniteSignature <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
      exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

private theorem unit_defect (s : Multiset OrbWeight) (hm : ∀ w ∈ s, w.IsMarked)
    (he : (s.map (fun w => (1 : ℚ) - w.invQ)).sum = 1) :
    s = {OrbWeight.infty} ∨ s = {OrbWeight.fin 2, OrbWeight.fin 2} := by
  have hb := defect_lower _ (no_one s hm)
  have hsum : ((weights s).map (fun m : ℕ => 1 - (m : ℚ)⁻¹)).sum = 1 := by
    have hh := euler_eq s
    unfold orbEuler at hh
    linarith
  let decode (m : ℕ) := if m = 0 then OrbWeight.infty else OrbWeight.fin m
  have hback : Multiset.map decode (↑(weights s) : Multiset ℕ) = s := by
    rw [show (↑(weights s) : Multiset ℕ) = s.map code from Multiset.sort_eq _ _,
      Multiset.map_map]
    refine (Multiset.map_congr rfl ?_).trans (Multiset.map_id' s)
    intro w hw
    specialize hm w hw
    cases w with
    | infty => rfl
    | fin n =>
      change 2 ≤ n at hm
      simp [code, decode, show n ≠ 0 by omega]
  have hno := no_one s hm
  rw [← hback]
  generalize weights s = ws at hb hsum hno ⊢
  match ws with
  | [] => norm_num at hsum
  | [a] =>
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hsum
    have ea : a = 0 := of_reciprocal (by rw [Nat.cast_zero, inv_zero]; linarith)
    subst a
    exact Or.inl rfl
  | [a,b] =>
    simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at hsum
    have ha := at_most_half (m := a) (by rintro rfl; simp at hno)
    have hb' := at_most_half (m := b) (by rintro rfl; simp at hno)
    have ea : a = 2 := of_reciprocal (by norm_num; linarith)
    have eb : b = 2 := of_reciprocal (by norm_num; linarith)
    subst a b
    exact Or.inr rfl
  | a :: b :: c :: tail =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hb
    linarith [Nat.cast_nonneg (α := ℚ) tail.length]

/-- Classification including punctures, with multiplicities. -/
public theorem classify (W : Multiset OrbWeight) (hw : ∀ w ∈ W, w.IsMarked)
    (he : orbEuler W = 0) :
    (W.count OrbWeight.infty = 2 ∧ W = {OrbWeight.infty, OrbWeight.infty}) ∨
    (W.count OrbWeight.infty = 1 ∧ W = {OrbWeight.infty, OrbWeight.fin 2, OrbWeight.fin 2}) ∨
    (W.count OrbWeight.infty = 0 ∧ IsParabolicFiniteSignature W) := by
  by_cases hi : OrbWeight.infty ∈ W
  · obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hi
    have hm (w) (h : w ∈ s) := hw w (Multiset.mem_cons.mpr (.inr h))
    have hsum : (s.map (fun w => (1 : ℚ) - w.invQ)).sum = 1 := by
      simp only [orbEuler, Multiset.map_cons, show OrbWeight.infty.invQ = 0 from rfl, Multiset.sum_cons] at he
      linarith
    rcases unit_defect s hm hsum with rfl | rfl
    · exact Or.inl ⟨by decide, rfl⟩
    · exact Or.inr (Or.inl ⟨by decide, rfl⟩)
  exact Or.inr (Or.inr ⟨Multiset.count_eq_zero.mpr hi,
    parabolic W hw (fun _ h eq => hi (eq ▸ h)) he⟩)

/-- A uniformly bounded defect of at least three is incompatible with
the exponential lower bound on the degrees of the intermediate maps. -/
public theorem unbounded_blocks (C : ℚ) (N : ℕ) :
    ¬ (∀ n ≥ N, ∃ (D : ℕ) (W : Multiset OrbWeight) (δ : ℚ),
        2 ^ n ≤ D ∧ (∀ w ∈ W, w.IsMarked) ∧ 3 ≤ δ ∧ δ ≤ C ∧
        (2 : ℚ) = (D : ℚ) * orbEuler W + δ) := by
  intro h
  obtain ⟨n,hn⟩ := exists_nat_gt (42 * (C - 2))
  obtain ⟨D,W,δ,hD,hw,hδ,hub,hrh⟩ := h (N + n) (Nat.le_add_right _ _)
  have hnD : n < D := lt_of_le_of_lt (Nat.le_add_left _ _) (Nat.lt_two_pow_self.trans_le hD)
  have bound := block_bound W hw D δ (Nat.zero_lt_of_lt hnD) hδ hrh
  linarith [(Nat.cast_lt (α := ℚ)).mpr hnD]

end CurveDML.Orbifold

/-! # Components of the transition graph and their orbifold weights -/

namespace CurveDML

private theorem tight_reciprocals (a b : ℕ)
    (h : ∀ ε : ℝ, 0 < ε → |(1 : ℝ) / a - 1 / (b : ℝ)| < ε) : a = b := by
  by_contra hab
  have hd : (1 : ℝ) / a ≠ 1 / (b : ℝ) := by
    simpa only [one_div, ne_eq, inv_inj, Nat.cast_inj] using hab
  exact (lt_irrefl _ (h _ (abs_pos.mpr (sub_ne_zero.mpr hd))))

private theorem high_separated (a τ : ℕ) (ha : a < τ)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 1 ≤ a ∧ τ ≤ b ∧
      |(1 : ℝ) / a - 1 / (b : ℝ)| < ε) : False := by
  obtain ⟨_,ha',_⟩ := ht 1 one_pos
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha'
  have gap := one_div_lt_one_div_of_lt ha0 (Nat.cast_lt.mpr ha)
  obtain ⟨b,_,hb,he⟩ := ht _ (sub_pos.mpr gap)
  have hb' := one_div_le_one_div_of_le (ha0.trans (Nat.cast_lt.mpr ha))
    (Nat.cast_le.mpr hb)
  linarith [(abs_lt.mp he).2]

private theorem weighted_sum {X Y : Type} [DecidableEq Y]
    (V : X → Y) (e : X → ℕ) (m : Y → OrbWeight) (D : ℕ) (F : Finset Y) (E : Finset X)
    (hf : ∀ u ∈ F, (E.filter (fun z => V z = u)).sum e = D)
    (hv : ∀ z ∈ E, V z ∈ F) :
    (∑ z ∈ E, (m (V z)).divQ (e z)) = (D : ℚ) * ∑ u ∈ F, (m u).invQ := by
  rw [← Finset.sum_fiberwise_of_maps_to hv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hs : (∑ z ∈ E.filter (fun z => V z = u), (e z : ℚ)) = D := by
    exact_mod_cast hf u hu
  rw [← hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  rw [(Finset.mem_filter.mp hz).2]
  cases m u with
  | infty => simp [OrbWeight.divQ, OrbWeight.invQ]
  | fin n =>
    by_cases hn : n = 0 <;> simp [OrbWeight.divQ, OrbWeight.invQ, hn, div_eq_mul_inv]

/-- The graph, label, orbifold and degree consequences of the subtree couplings. -/
public theorem proof_lem_5_1_and_sec_6_orbifold_euler_gap_and_block_contradiction :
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
          (2 : ℚ) = (D : ℚ) * orbEuler W + Δ)) := by
  refine ⟨?_, ?_, ?_, fun W h => ⟨Orbifold.gap W h, Orbifold.classify W h⟩,
    Orbifold.unbounded_blocks⟩
  · intro V _ _ adj J n hJ hs hb u
    classical
    let A := Finset.univ.filter (fun v => SameComponent adj u v)
    have hsum : ∑ v ∈ A, J u v = 1 := by
      refine (Finset.sum_filter_of_ne ?_).trans (hJ.2 u)
      intro v _ hv
      exact hs u v (lt_of_le_of_ne (hJ.1 u v) (Ne.symm hv))
    have h : (1 : ℝ) ≤ ∑ _v ∈ A, (1/2 : ℝ)^n :=
      hsum.ge.trans (Finset.sum_le_sum (s := A) (fun v _ => hb u v))
    rw [Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity), one_mul] at h
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact_mod_cast h
  · intro V _ adj lab h u v huv
    have edge (x y : V) (hxy : adj x y) : lab x = lab y := by
      rcases h x y hxy with ⟨τ, _, hlow, hex⟩ | ⟨a,b,_,_,hx,hy,hclose⟩
      · have hx := hlow x
        have hy := hlow y
        cases h₁ : lab x <;> cases h₂ : lab y <;>
          simp only [h₁, h₂] at hx hy hex
        · congr 1
          apply tight_reciprocals
          intro ε hε
          obtain ⟨_,_,_,_,rfl,rfl,hε'⟩ := hex ε hε
          exact hε'
        · exfalso
          apply high_separated _ τ hx
          intro ε hε
          obtain ⟨_,b,ha,_,rfl,hb,hε'⟩ := hex ε hε
          exact ⟨b,ha,hb,hε'⟩
        · exfalso
          apply high_separated _ τ hy
          intro ε hε
          obtain ⟨a,_,_,hb,ha,rfl,hε'⟩ := hex ε hε
          exact ⟨a,hb,ha,by rwa [abs_sub_comm]⟩
        · rfl
      · rw [hx, hy, tight_reciprocals a b hclose]
    induction huv with
    | rel x y hxy => exact edge x y hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  · intro X Y _ _ V e m D F E _ hf hv hrh
    have hsum : (∑ z ∈ E, (e z : ℚ)) = (D : ℚ) * ∑ _u ∈ F, (1 : ℚ) := by
      rw [← Finset.sum_fiberwise_of_maps_to hv, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u hu
      rw [mul_one]
      exact_mod_cast hf u hu
    rw [Finset.sum_sub_distrib, hsum] at hrh
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, weighted_sum V e m D F E hf hv]
    linarith

end CurveDML
