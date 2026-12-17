-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Heights, periodicity and arithmetic structure of orbit times -/

namespace CurveDML
open Filter Topology

/-- The normalized heights with the uniform error subtracted increase
to their supremum. Shifting by one iterate multiplies that supremum by d. -/
private theorem canonical_height :
    ∀ (X : Type) (f : X → X) (h₁ : X → ℝ) (d : ℕ) (C : ℝ),
      2 ≤ d → 0 ≤ C → HasHeightScaling f h₁ d C →
      ∃ h_hat : X → ℝ,
        (∀ z, h_hat (f z) = (d : ℝ) * h_hat z) ∧
        (∀ z j, |h₁ (f^[j] z) - ((d : ℝ) ^ j) * h_hat z| ≤ C / ((d : ℝ) - 1)) ∧
        ((∃ B : ℝ, ∀ z, B ≤ h₁ z) → ∀ z, 0 ≤ h_hat z) ∧
        (∀ z, HasOrbitNorthcott f h₁ z →
          Set.Infinite {y : X | ∃ n : ℕ, f^[n] z = y} → 0 < h_hat z) := by
  intro X f h d C hd hC hs
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans hd1
  let E := C / ((d : ℝ) - 1)
  have hE : 0 ≤ E := div_nonneg hC (sub_nonneg.mpr hd1.le)
  have hEC : E * ((d : ℝ) - 1) = C := div_mul_cancel₀ _ (sub_pos.mpr hd1).ne'
  let u (z : X) (n : ℕ) := (h (f^[n] z) - E) / (d : ℝ)^n
  let H (z : X) := ⨆ n, u z n
  have upper (z : X) (n : ℕ) : h (f^[n] z) + E ≤ (h z + E) * (d : ℝ)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc]
      linarith only [(abs_le.mp (hs (f^[n] z))).2, hEC,
        mul_le_mul_of_nonneg_right ih hd0.le]
  have ub (z : X) (n : ℕ) : u z n ≤ h z + E :=
    (div_le_iff₀ (pow_pos hd0 n)).mpr (by linarith only [hE, upper z n])
  have leH (z : X) (n : ℕ) : u z n ≤ H z :=
    le_ciSup (f := u z) ⟨h z + E, by rintro _ ⟨j,rfl⟩; exact ub z j⟩ n
  have lower (z : X) : h z - E ≤ H z := by simpa [u] using leH z 0
  have scale (z : X) : H (f z) = d * H z := by
    have shift (n : ℕ) : u (f z) n = (d : ℝ) * u z (n+1) := by
      simp only [u, Function.iterate_succ_apply, pow_succ]
      field_simp
    apply le_antisymm
    · apply ciSup_le
      intro n
      rw [shift]
      exact mul_le_mul_of_nonneg_left (leH z _) hd0.le
    rw [mul_comm, ← le_div_iff₀ hd0]
    apply ciSup_le
    intro n
    rw [le_div_iff₀ hd0, mul_comm]
    cases n with
    | zero =>
      simp only [u, Function.iterate_zero_apply, pow_zero, div_one]
      linarith only [lower (f z), (abs_le.mp (hs z)).1, hEC]
    | succ n => rw [← shift]; exact leH _ _
  have err (z : X) (n : ℕ) : |h (f^[n] z) - (d : ℝ)^n * H z| ≤ E := by
    have hn : H (f^[n] z) = (d : ℝ)^n * H z := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', scale, ih, pow_succ', mul_assoc]
    rw [← hn]
    have hu : H (f^[n] z) ≤ h (f^[n] z) + E := ciSup_le (ub _)
    exact abs_le.mpr ⟨by linarith, by linarith [lower (f^[n] z)]⟩
  refine ⟨H, scale, err, ?_, ?_⟩
  · rintro ⟨B,hB⟩ z
    by_contra! hneg
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt ((E - B) / (-H z)) hd1
    have hbig := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hj
    linarith only [hbig, hB (f^[j] z), (abs_le.mp (err z j)).2]
  · intro z hn hi
    by_contra! hnp
    apply hi
    apply (hn E).subset
    rintro y ⟨n,rfl⟩
    exact ⟨⟨n,rfl⟩, by linarith only [(abs_le.mp (err z n)).2,
      mul_nonpos_of_nonneg_of_nonpos (pow_pos hd0 n).le hnp]⟩

private theorem mixed_heights :
    ∀ (X : Type) (f₁ f₂ : X → X) (h₁ : X → ℝ) (d₁ : ℕ) (C₁ C₂ α β : ℝ) (a₁ a₂ : X),
      2 ≤ d₁ → 0 ≤ C₁ → 0 ≤ C₂ → 0 < α →
      HasHeightScaling f₁ h₁ d₁ C₁ →
      HasHeightScaling f₂ h₁ 1 C₂ →
      HasOrbitNorthcott f₁ h₁ a₁ →
      Set.Infinite {y : X | ∃ n : ℕ, f₁^[n] a₁ = y} →
      Set.Finite {n : ℕ | h₁ (f₁^[n] a₁) ≤ α * h₁ (f₂^[n] a₂) + β} := by
  intro X f g h d C L α β a b hd hc hl hα hf hg hn hi
  obtain ⟨H,_,he,_,hp⟩ := canonical_height X f h d C hd hc hf
  have hpos := hp a hn hi
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have lin (n : ℕ) : h (g^[n] b) ≤ h b + n * L := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hu := (abs_le.mp (hg (g^[n] b))).2
      rw [Function.iterate_succ_apply', Nat.cast_succ]
      norm_num at hu
      linarith
  let K := α * h b + β + C / ((d : ℝ) - 1)
  have limit : Tendsto (fun n : ℕ => K / (d : ℝ)^n + (α*L) * (n / (d : ℝ)^n))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := K)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt hd1)).add
        ((tendsto_pow_const_div_const_pow_of_one_lt 1 hd1).const_mul (α*L))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (limit.eventually (gt_mem_nhds hpos))
  apply (Set.finite_Iio N).subset
  intro n hh
  change h (f^[n] a) ≤ α * h (g^[n] b) + β at hh
  change n < N
  by_contra! hn'
  have hs : K / (d : ℝ)^n + α*L * (n / (d : ℝ)^n) < H a := hN n hn'
  rw [← mul_div_assoc, ← add_div, div_lt_iff₀ (by positivity)] at hs
  dsimp [K] at hs
  linarith only [hh, hs, (abs_le.mp (he a n)).1, mul_le_mul_of_nonneg_left (lin n) hα.le]

private theorem bezout_finite :
    ∀ (CurveT PtT : Type) (N B : ℕ)
      (W : Fin N → Finset PtT)
      (chooseVal : CurveT → ∀ j : Fin N, {w : PtT // w ∈ W j})
      (Fam : Set CurveT),
      B < N →
      (∀ Y₁ ∈ Fam, ∀ Y₂ ∈ Fam, Y₁ ≠ Y₂ →
        Nat.card {j : Fin N // chooseVal Y₁ j = chooseVal Y₂ j} ≤ B) →
      Set.Finite Fam := by
  intro Y X N B W chooseVal Fam hN hsep
  classical
  apply Set.Finite.of_injOn (f := chooseVal) (t := Set.univ)
    (fun _ _ => Set.mem_univ _) _ (Set.finite_univ)
  intro y hy z hz heq
  by_contra hne
  have h := hsep y hy z hz hne
  have hall : ∀ j, chooseVal y j = chooseVal z j := congrFun heq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  simp [hall] at h
  omega

/-- One bounded coordinate bounds the whole tuple. Finite boxes and an
infinite fibre of the label map give two strictly ordered times. -/
private theorem comparable_escape :
    ∀ (r : ℕ) (d : Fin r → ℕ) (c : ℝ) (seq : ℕ → Fin r → ℕ),
      (∀ i, 2 ≤ d i) → 1 ≤ c →
      Function.Injective seq →
      (∀ m, IsComparableTuple d c (seq m)) →
      (∀ B : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ i, B ≤ seq m i) ∧
      (∀ (Y : Type) (S : Set Y) (lab : ℕ → Y),
        Set.Finite S → (∀ m, lab m ∈ S) →
        ∃ m₁ m₂ : ℕ, lab m₁ = lab m₂ ∧ ∀ i, seq m₁ i < seq m₂ i) := by
  intro r d c seq hd _ inj comp
  classical
  have escape (B : ℕ) : ∃ m₀, ∀ m ≥ m₀, ∀ i, B ≤ seq m i := by
    let A := Finset.univ.sup d
    obtain ⟨K,hK⟩ := exists_nat_gt c
    let box := {x : Fin r → ℕ | ∀ i, x i < K * A ^ B}
    have hbox : box.Finite := Set.Finite.pi' (t := fun _ => Set.Iio (K * A ^ B))
      (fun _ => Set.finite_Iio _)
    obtain ⟨m₀,hm⟩ := (hbox.preimage inj.injOn).bddAbove
    refine ⟨m₀+1, ?_⟩
    intro m hmo i
    by_contra! hi
    have hmem : seq m ∈ box := by
      intro j
      have hdj : seq m j < d j ^ (seq m j) :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (hd j) _)
      have hji : d j ^ seq m j ≤ K * d i ^ seq m i := by
        have hh := (comp m j i).trans
          (mul_le_mul_of_nonneg_right hK.le (by positivity))
        exact_mod_cast hh
      exact hdj.trans_le (hji.trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (show d i ≤ A from Finset.le_sup (Finset.mem_univ i)) _).trans
          (Nat.pow_le_pow_right (by
            have : d i ≤ A := Finset.le_sup (Finset.mem_univ i)
            specialize hd i
            omega) hi.le))))
    exact Nat.not_lt_of_ge (hm (show m ∈ seq ⁻¹' box from hmem)) hmo
  refine ⟨escape, ?_⟩
  intro Y S lab hs hl
  let _ := hs.to_subtype
  let f : ℕ → S := fun m => ⟨lab m, hl m⟩
  obtain ⟨y,hy⟩ := Finite.exists_infinite_fiber f
  have inf := Set.infinite_coe_iff.mp hy
  obtain ⟨m,hm⟩ := inf.nonempty
  obtain ⟨M,hM⟩ := escape (Finset.univ.sup (seq m) + 1)
  obtain ⟨n,hn,hn'⟩ := inf.exists_gt M
  have he : f m = f n := (show f m = y from hm).trans (show f n = y from hn).symm
  refine ⟨m,n, congrArg Subtype.val he, ?_⟩
  intro i
  exact Nat.lt_of_le_of_lt (Finset.le_sup (f := seq m) (Finset.mem_univ i)) (hM n hn'.le i)

/-- Use successive powers of one coordinate as thresholds, taking the first
power meeting that threshold in every other coordinate. This avoids rounding logs. -/
private theorem comparable_sequence :
    ∀ (r : ℕ) (d : Fin r → ℕ),
      1 ≤ r → (∀ i, 2 ≤ d i) →
      ∃ (c : ℝ) (seq : ℕ → Fin r → ℕ),
        1 ≤ c ∧ Function.Injective seq ∧
        (∀ m i, 1 ≤ seq m i) ∧
        (∀ m, IsComparableTuple d c (seq m)) := by
  intro r d hr hd
  classical
  let j : Fin r := ⟨0,hr⟩
  let threshold (m : ℕ) := d j ^ (m+1)
  have reach (m : ℕ) (i : Fin r) : ∃ n, threshold m ≤ d i ^ n :=
    ⟨threshold m, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hd i) _)⟩
  let seq (m : ℕ) (i : Fin r) := Nat.find (reach m i)
  have lb (m : ℕ) (i : Fin r) : threshold m ≤ d i ^ seq m i := Nat.find_spec (reach m i)
  have pos (m : ℕ) (i : Fin r) : 1 ≤ seq m i := by
    have hgt : 1 < threshold m := Nat.one_lt_pow (by omega) (hd j)
    have hh := lb m i
    by_contra! hn
    rw [show seq m i = 0 by omega,pow_zero] at hh
    omega
  have ub (m : ℕ) (i : Fin r) : d i ^ seq m i ≤ d i * threshold m := by
    have hl : seq m i - 1 < seq m i := Nat.sub_lt (pos m i) one_pos
    have hprev := lt_of_not_ge (Nat.find_min (reach m i) hl)
    calc
      d i ^ seq m i = d i ^ (seq m i - 1 + 1) := by rw [Nat.sub_add_cancel (pos m i)]
      _ ≤ d i * threshold m := by rw [pow_succ']; exact Nat.mul_le_mul_left _ hprev.le
  let D := Finset.univ.sup d
  have hD (i) : d i ≤ D := Finset.le_sup (Finset.mem_univ _)
  have hj (m) : seq m j = m+1 :=
    le_antisymm (Nat.find_min' (reach m j) (le_refl _))
      ((Nat.pow_le_pow_iff_right (hd j)).mp (lb m j))
  refine ⟨D,seq,?_,?_,pos,?_⟩
  · exact_mod_cast (show 1 ≤ D by have := hD j; specialize hd j; omega)
  · intro m n he
    exact Nat.succ.inj ((hj m).symm.trans ((congrFun he j).trans (hj n)))
  · intro m i k
    exact_mod_cast ((ub m i).trans (Nat.mul_le_mul (hD i) (lb m k)))

/-- Reindex a finite family of basic translates by natural numbers. -/
private theorem finite_family {r : ℕ} {ι : Type} (s : Set ι) (hs : s.Finite)
    (u : ι → Fin r → ℕ) (H : ι → AddSubgroup (Fin r → ℤ)) (S : Set (Fin r → ℕ))
    (he : ∀ n, n ∈ S ↔ ∃ j ∈ s, n ∈ BasicHitSet (u j) (H j)) :
    IsFiniteUnionBasicHitSets S := by
  classical
  let _ := hs.to_subtype
  let _ := Encodable.ofCountable s
  let enc := Encodable.encode (α := s)
  have hinj : Function.Injective enc := Encodable.encode_injective
  let I := (Set.finite_range enc).toFinset
  refine ⟨I, Function.extend enc (fun j => u j.val) (fun _ => 0),
    Function.extend enc (fun j => H j.val) (fun _ => ⊥), ?_⟩
  ext n
  simp only [Set.mem_iUnion, he]
  constructor
  · rintro ⟨j,hj,h⟩
    refine ⟨enc ⟨j,hj⟩, (Set.Finite.mem_toFinset _).mpr ⟨⟨j,hj⟩,rfl⟩, ?_⟩
    rwa [hinj.extend_apply, hinj.extend_apply]
  · rintro ⟨k,hk,h⟩
    obtain ⟨j,rfl⟩ := (Set.Finite.mem_toFinset _).mp hk
    rw [hinj.extend_apply, hinj.extend_apply] at h
    exact ⟨j.val,j.property,h⟩

/-- Finite exceptional sets are finite unions of translates of the zero subgroup. -/
public theorem finite_basic_of_finite {r : ℕ} {S : Set (Fin r → ℕ)} (hs : S.Finite) :
    IsFiniteUnionBasicHitSets S := by
  apply finite_family S hs id (fun _ => ⊥)
  intro n
  constructor
  · intro hn
    exact ⟨n,hn,0,AddSubgroup.mem_bot.mpr rfl,fun _ => rfl⟩
  · rintro ⟨u,hu,v,hv,h⟩
    have h0 := AddSubgroup.mem_bot.mp hv
    have heq : n = u := by
      funext i
      have hi : (v i : ℤ) = 0 := congrFun h0 i
      simpa [show v i = 0 by omega] using h i
    exact heq.symm ▸ hu

section Rays
variable {ι : Type*} [Fintype ι] [Nonempty ι]

omit [Fintype ι] [Nonempty ι] in
private theorem rays_of_cover (t : ι → ℕ) (hits box : Set (ι → ℕ)) (hbox : box.Finite)
    (cover : ∀ n ∈ hits, ∃ r ∈ box, ∃ k : ℕ, n = fun i => r i + k * t i)
    (hstep : ∀ n ∈ hits, (fun i => n i + t i) ∈ hits) :
    ∃ starts : Set (ι → ℕ), starts.Finite ∧
      ∀ n, n ∈ hits ↔ ∃ u ∈ starts, ∃ k : ℕ, n = fun i => u i + k * t i := by
  classical
  let ray (r : ι → ℕ) (k : ℕ) := fun i => r i + k * t i
  let active := {r : ι → ℕ | r ∈ box ∧ ∃ k, ray r k ∈ hits}
  have hact : active.Finite := hbox.subset (fun _ hr => hr.1)
  let first (r : ι → ℕ) := if hr : r ∈ active then Nat.find hr.2 else 0
  refine ⟨(fun r => ray r (first r)) '' active, hact.image _, ?_⟩
  intro n
  constructor
  · intro hn
    obtain ⟨r,hr,k,hk⟩ := cover n hn
    have hhit : ray r k ∈ hits := by rwa [show ray r k = n from hk.symm]
    have ha : r ∈ active := ⟨hr, k, hhit⟩
    have hle : first r ≤ k := by
      simp only [first, dite_eq_left ha]
      exact Nat.find_min' ha.2 hhit
    refine ⟨ray r (first r), ⟨r, ha, rfl⟩, k - first r, ?_⟩
    funext i
    change n i = r i + first r * t i + (k - first r) * t i
    rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hle]
    exact congrFun hk i
  · rintro ⟨_, ⟨r,ha,rfl⟩, k, rfl⟩
    induction k with
    | zero =>
      simp only [zero_mul, add_zero, first, dite_eq_left ha]
      exact Nat.find_spec ha.2
    | succ k ih =>
      simpa only [Nat.succ_mul, add_assoc] using hstep _ ih


omit [Fintype ι] in
/-- The nonnegative orthant cuts out exactly the nonnegative multiples
of a strictly positive integral vector in its cyclic subgroup. -/
public theorem ray_iff (t : ι → ℕ) (ht : ∀ i, 0 < t i) (u n : ι → ℕ) :
    (∃ k : ℕ, n = fun i => u i + k * t i) ↔
    ∃ x : ι → ℕ, (fun i => (x i : ℤ)) ∈ AddSubgroup.zmultiples (fun i => (t i : ℤ)) ∧
      n = u + x := by
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨fun i => k * t i, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩, rfl⟩
    funext i
    simp only [Pi.smul_apply, Int.zsmul_eq_mul, Int.natCast_mul]
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have heq (i : ι) : k * (t i : ℤ) = (x i : ℤ) := congrFun hk i
    obtain ⟨j⟩ := ‹Nonempty ι›
    have hk0 : 0 ≤ k := by
      by_contra! hneg
      have h := mul_neg_of_neg_of_pos hneg (Int.natCast_pos.mpr (ht j))
      rw [heq j] at h
      exact h.not_ge (Int.natCast_nonneg _)
    refine ⟨k.toNat, ?_⟩
    funext i
    change u i + x i = u i + k.toNat * t i
    apply congrArg (u i + ·)
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul, Int.toNat_of_nonneg hk0, heq i]


end Rays

private theorem basic_of_cover {r : ℕ} [Nonempty (Fin r)] (t : Fin r → ℕ)
    (ht : ∀ i, 0 < t i) (S box : Set (Fin r → ℕ)) (hbox : box.Finite)
    (cover : ∀ n ∈ S, ∃ v ∈ box, ∃ k : ℕ, n = fun i => v i + k * t i)
    (hstep : ∀ n ∈ S, (fun i => n i + t i) ∈ S) :
    IsFiniteUnionBasicHitSets S := by
  obtain ⟨s,hs,he⟩ := rays_of_cover t S box hbox cover hstep
  apply finite_family s hs id (fun _ => AddSubgroup.zmultiples (fun i => (t i : ℤ)))
  intro n
  simp only [he, ray_iff t ht, BasicHitSet, Set.mem_ofPred_eq, id_eq]
  simp only [funext_iff, Pi.add_apply]

/-- Bounded deviations in the normalized times imply finitely many residuals. -/
private theorem residual_box :
    ∀ (r : ℕ) (t : Fin r → ℕ) (C : ℝ) (S : Set (Fin r → ℕ)),
      1 ≤ r → (∀ i, 0 < t i) → 0 ≤ C →
      (∀ n ∈ S, (fun i => n i + t i) ∈ S) →
      (∀ n ∈ S, ∀ i j : Fin r,
        |(n i : ℝ) / (t i : ℝ) - (n j : ℝ) / (t j : ℝ)| ≤ C) →
      IsFiniteUnionBasicHitSets S := by
  intro r t C S hr ht _ step cmp
  classical
  let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  obtain ⟨K,hK⟩ := exists_nat_gt C
  let box := {v : Fin r → ℕ | ∀ i, v i < (K+1)*t i}
  have hbox : box.Finite := Set.Finite.pi' (t := fun i => Set.Iio ((K+1) * t i))
    (fun _ => Set.finite_Iio _)
  apply basic_of_cover t ht S box hbox _ step
  intro n hn
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => n i / t i) Finset.univ_nonempty
  let k := n j / t j
  have hle (i : Fin r) : k * t i ≤ n i :=
    (Nat.mul_le_mul_right _ (hj i (Finset.mem_univ i))).trans (Nat.div_mul_le_self _ _)
  refine ⟨fun i => n i - k * t i, ?_, k, funext fun i => (Nat.sub_add_cancel (hle i)).symm⟩
  intro i
  have htpos (a : Fin r) : (0 : ℝ) < t a := Nat.cast_pos.mpr (ht a)
  have hj' : (n j : ℝ) / t j < (k : ℝ) + 1 := by
    apply (div_lt_iff₀ (htpos j)).mpr
    have h : n j < (k + 1) * t j := Nat.lt_mul_of_div_lt (Nat.lt_succ_self k) (ht j)
    exact_mod_cast h
  have hi : (n i : ℝ) / t i < (k : ℝ) + (K + 1) := by
    linarith [(abs_le.mp (cmp n hn i j)).2]
  have h : n i < (k + (K+1)) * t i := by
    exact_mod_cast (div_lt_iff₀ (htpos i)).mp hi
  rw [Nat.add_mul] at h
  specialize hle i
  change n i - k * t i < _
  omega

section Degrees
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Subtracting as many common periods as possible leaves a bounded tuple. -/
private theorem residual_bound (d t n : ι → ℕ) (D c : ℕ)
    (hd : ∀ i, 2 ≤ d i) (ht : ∀ i, 0 < t i) (hD : ∀ i, d i ^ t i = D)
    (hcomp : ∀ i j, d i ^ n i ≤ c * d j ^ n j) :
    ∃ (r : ι → ℕ) (k : ℕ), (∀ i, r i < c * D) ∧ n = fun i => r i + k * t i := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => n i / t i) Finset.univ_nonempty
  let k := n j / t j
  let r := fun i => n i - k * t i
  have split (i : ι) : n i = r i + k * t i := by
    have hle : k * t i ≤ n i :=
      (Nat.mul_le_mul_right _ (hj i (Finset.mem_univ i))).trans (Nat.div_mul_le_self _ _)
    exact (Nat.sub_add_cancel hle).symm
  refine ⟨r, k, ?_, funext split⟩
  intro i
  have hpos (a : ι) : 0 < d a := lt_of_lt_of_le (by decide) (hd a)
  have hDpos : 0 < D := hD j ▸ pow_pos (hpos j) _
  have hjpow : d j ^ n j ≤ D ^ (k+1) := by
    rw [← hD j, ← pow_mul]
    exact Nat.pow_le_pow_right (hpos j) (Nat.lt_mul_div_succ _ (ht j)).le
  have hpow : d i ^ r i ≤ c * D := by
    apply Nat.le_of_mul_le_mul_left (c := D ^ k) _ (pow_pos hDpos _)
    calc
      D ^ k * d i ^ r i = d i ^ n i := by
        rw [← hD i, ← pow_mul, mul_comm (t i), mul_comm, ← pow_add, ← split i]
      _ ≤ c * d j ^ n j := hcomp i j
      _ ≤ c * D ^ (k+1) := Nat.mul_le_mul_left _ hjpow
      _ = D ^ k * (c * D) := by rw [pow_succ, ← mul_assoc, mul_comm c, mul_assoc]
  exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left (hd i) _).trans hpow)


end Degrees

/-- A log-free version of the progression step from multiplicative comparison.
Cancel the common degree to the maximal allowable period power. -/
public theorem finite_basic_of_comparable {r : ℕ} (d t : Fin r → ℕ) (c : ℝ)
    (S : Set (Fin r → ℕ)) (hr : 1 ≤ r) (hd : ∀ i, 2 ≤ d i) (ht : ∀ i, 0 < t i)
    (hD : ∀ i j, d i ^ t i = d j ^ t j)
    (hs : ∀ n ∈ S, (fun i => n i + t i) ∈ S)
    (hc : ∀ n ∈ S, IsComparableTuple d c n) : IsFiniteUnionBasicHitSets S := by
  let a : Fin r := ⟨0,hr⟩
  let _ : Nonempty (Fin r) := ⟨a⟩
  let D := d a ^ t a
  obtain ⟨K,hK⟩ := exists_nat_gt c
  let box := {v : Fin r → ℕ | ∀ i, v i < K * D}
  have hbox : box.Finite := Set.Finite.pi' (t := fun _ => Set.Iio (K * D))
    (fun _ => Set.finite_Iio _)
  apply basic_of_cover t ht S box hbox _ hs
  intro n hn
  have hnat (i j) : d i ^ n i ≤ K * d j ^ n j := by
    exact_mod_cast (hc n hn i j).trans (mul_le_mul_of_nonneg_right hK.le (by positivity))
  obtain ⟨v,k,hv,he⟩ := residual_bound d t n D K hd ht (fun i => hD i a) hnat
  exact ⟨v, hv, k, he⟩

/-- If every nonnegative difference of hits translates hits to hits, the
nonempty set is one progression (with step zero in the singleton case). -/
private theorem one_progression (S : Set ℕ) (hne : S.Nonempty)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → ∀ z ∈ S, z + (y - x) ∈ S) :
    ∃ a b, S = ArithProg a b := by
  classical
  have h : ∃ n, n ∈ S := hne
  let a := Nat.find h
  have ha : a ∈ S := Nat.find_spec h
  have hmin : ∀ n ∈ S, a ≤ n := fun _ hn => Nat.find_min' h hn
  by_cases hex : ∃ b : ℕ, 0 < b ∧ a + b ∈ S
  · let b := Nat.find hex
    obtain ⟨hb,hb'⟩ : 0 < b ∧ a + b ∈ S := Nat.find_spec hex
    have ray (k : ℕ) : a + k*b ∈ S := by
      induction k with
      | zero => simpa using ha
      | succ k ih =>
        simpa [Nat.succ_mul, add_assoc] using hs a ha (a+b) hb' (by omega) _ ih
    refine ⟨a,b,?_⟩
    ext n
    constructor
    · intro hn
      have ha' := hmin n hn
      let k := (n-a)/b
      have decomp : k*b + (n-a)%b = n-a := by
        rw [Nat.mul_comm]
        exact Nat.div_add_mod _ _
      have hl : a + k*b ≤ n := by omega
      have hrem : a + (n-a)%b ∈ S := by
        rw [show (n-a)%b = n - (a + k*b) by omega]
        exact hs _ (ray k) _ hn hl _ ha
      have ht := Nat.mod_lt (n-a) hb
      have hzero : (n-a)%b = 0 := by
        by_contra! hne'
        exact Nat.find_min hex ht ⟨Nat.pos_of_ne_zero hne', hrem⟩
      exact ⟨k, by omega⟩
    · rintro ⟨k,rfl⟩
      exact ray k
  · refine ⟨a,0,?_⟩
    ext n
    constructor
    · intro hn
      have ha' := hmin n hn
      refine ⟨0, ?_⟩
      by_contra hne'
      exact hex ⟨n-a, by omega, by rwa [Nat.add_sub_of_le ha']⟩
    · rintro ⟨k,rfl⟩
      simpa using ha

private theorem union_progressions (I : Finset ℕ) (T : ℕ → Set ℕ)
    (h : ∀ i, ∀ x ∈ T i, ∀ y ∈ T i, x ≤ y → ∀ z ∈ T i, z + (y-x) ∈ T i) :
    IsFiniteUnionArithProgAndFinite (⋃ i ∈ I, T i) := by
  classical
  have cover (i : ℕ) : ∃ a b, (T i).Nonempty → T i = ArithProg a b := by
    by_cases hn : (T i).Nonempty
    · obtain ⟨a,b,he⟩ := one_progression (T i) hn (h i)
      exact ⟨a,b,fun _ => he⟩
    exact ⟨0,0,fun hh => (hn hh).elim⟩
  choose a b he using cover
  let J := I.filter (fun i => (T i).Nonempty)
  refine ⟨(J.filter (fun i => b i = 0)).image a, J.filter (fun i => 0 < b i),
    a,b,fun _ hi => (Finset.mem_filter.mp hi).2, ?_⟩
  ext n
  simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_image,
    J, Finset.mem_filter]
  constructor
  · rintro ⟨i,hi,hn⟩
    have hne : (T i).Nonempty := ⟨n,hn⟩
    rw [he i hne] at hn
    rcases Nat.eq_zero_or_pos (b i) with hb|hb
    · obtain ⟨k,hk⟩ := hn
      exact Or.inl ⟨i,⟨⟨hi,hne⟩,hb⟩,by simpa [hb] using hk.symm⟩
    exact Or.inr ⟨i,⟨⟨hi,hne⟩,hb⟩,hn⟩
  · rintro (⟨i,⟨⟨hi,hne⟩,_⟩,rfl⟩ | ⟨i,⟨⟨hi,hne⟩,_⟩,hn⟩)
    · refine ⟨i,hi,?_⟩
      rw [he i hne]
      exact ⟨0,by simp⟩
    exact ⟨i,hi,by rwa [he i hne]⟩

private theorem point_test :
    ∀ (X : Type) (f : X → X) (a c : X),
      IsFiniteUnionArithProgAndFinite {n : ℕ | f^[n] a = c} := by
  intro X f a c
  let T := {n : ℕ | f^[n] a = c}
  have hh : (⋃ _i ∈ ({0} : Finset ℕ), T) = T := by simp
  change IsFiniteUnionArithProgAndFinite T
  rw [← hh]
  apply union_progressions
  intro _ x hx y hy hxy z hz
  change f^[x] a = c at hx
  change f^[z] a = c at hz
  change f^[z + (y - x)] a = c
  rw [Nat.add_comm, Function.iterate_add_apply, hz, ← hx, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hxy]
  exact (show f^[y] a = c from hy).trans hx.symm

private theorem diagonal_test :
    ∀ (r : ℕ) (S : Set (Fin r → ℕ)),
      IsFiniteUnionBasicHitSets S →
      IsFiniteUnionArithProgAndFinite {n : ℕ | (fun _ : Fin r => n) ∈ S} := by
  rintro r S ⟨I,u,H,rfl⟩
  let T (i : ℕ) := {n : ℕ | (fun _ : Fin r => n) ∈ BasicHitSet (u i) (H i)}
  have hh : {n : ℕ | (fun _ : Fin r => n) ∈ ⋃ i ∈ I, BasicHitSet (u i) (H i)} =
      ⋃ i ∈ I, T i := by
    ext n
    simp [T]
  rw [hh]
  apply union_progressions
  rintro i x ⟨vx,hx,ex⟩ y ⟨vy,hy,ey⟩ hxy z ⟨vz,hz,ez⟩
  refine ⟨fun j => vz j + (y-x), ?_, ?_⟩
  · have he : (fun j => ((vz j + (y-x) : ℕ) : ℤ)) =
        (fun j => (vz j : ℤ)) + ((fun j => (vy j : ℤ)) - fun j => (vx j : ℤ)) := by
      funext j
      simp only [Pi.add_apply, Pi.sub_apply, Int.natCast_add, Int.natCast_sub hxy]
      have hxj : x = u i j + vx j := ex j
      have hyj : y = u i j + vy j := ey j
      omega
    rw [he]
    exact (H i).add_mem hz ((H i).sub_mem hy hx)
  · intro j
    exact (congrArg (· + (y-x)) (ez j)).trans (Nat.add_assoc _ _ _)

private def combineSubgroups {p q : ℕ}
    (H : AddSubgroup (Fin p → ℤ)) (K : AddSubgroup (Fin q → ℤ)) :
    AddSubgroup (Fin (p+q) → ℤ) where
  carrier := {v | (fun i => v (Fin.castAdd q i)) ∈ H ∧ (fun j => v (Fin.natAdd p j)) ∈ K}
  zero_mem' := ⟨H.zero_mem, K.zero_mem⟩
  add_mem' := fun hx hy => ⟨H.add_mem hx.1 hy.1, K.add_mem hx.2 hy.2⟩
  neg_mem' := fun hx => ⟨H.neg_mem hx.1, K.neg_mem hx.2⟩

private theorem combine_iff {p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ)
    (H : AddSubgroup (Fin p → ℤ)) (K : AddSubgroup (Fin q → ℤ)) (n : Fin (p+q) → ℕ) :
    n ∈ BasicHitSet (Fin.append a b) (combineSubgroups H K) ↔
      (fun i => n (Fin.castAdd q i)) ∈ BasicHitSet a H ∧
      (fun j => n (Fin.natAdd p j)) ∈ BasicHitSet b K := by
  constructor
  · rintro ⟨v,⟨hv₁,hv₂⟩,he⟩
    refine ⟨⟨fun i => v (Fin.castAdd q i),hv₁,?_⟩,⟨fun j => v (Fin.natAdd p j),hv₂,?_⟩⟩
    · intro i
      simpa only [Fin.append_left] using he (Fin.castAdd q i)
    · intro j
      simpa only [Fin.append_right] using he (Fin.natAdd p j)
  · rintro ⟨⟨x,hx,ex⟩,⟨y,hy,ey⟩⟩
    refine ⟨Fin.append x y, ⟨?_,?_⟩,?_⟩
    · simpa only [Fin.append_left] using hx
    · simpa only [Fin.append_right] using hy
    · intro i
      induction i using Fin.addCases with
      | left j => simpa only [Fin.append_left] using ex j
      | right j => simpa only [Fin.append_right] using ey j

private theorem product_test :
    ∀ (r₁ r₂ : ℕ) (S₁ : Set (Fin r₁ → ℕ)) (S₂ : Set (Fin r₂ → ℕ)),
      IsFiniteUnionBasicHitSets S₁ → IsFiniteUnionBasicHitSets S₂ →
      IsFiniteUnionBasicHitSets
        {n : Fin (r₁ + r₂) → ℕ |
          (fun i : Fin r₁ => n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right r₁ r₂)⟩) ∈ S₁ ∧
          (fun j : Fin r₂ => n ⟨r₁ + j.1, Nat.add_lt_add_left j.2 r₁⟩) ∈ S₂} := by
  rintro p q _ _ ⟨I,a,H,rfl⟩ ⟨J,b,K,rfl⟩
  apply finite_family _ (I.finite_toSet.prod J.finite_toSet)
    (fun ij => Fin.append (a ij.1) (b ij.2))
    (fun ij => combineSubgroups (H ij.1) (K ij.2))
  intro n
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Finset.mem_coe]
  constructor
  · rintro ⟨⟨i,hi,hx⟩,⟨j,hj,hy⟩⟩
    exact ⟨(i,j),⟨hi,hj⟩,(combine_iff _ _ _ _ _).mpr ⟨hx,hy⟩⟩
  · rintro ⟨⟨i,j⟩,⟨hi,hj⟩,hxy⟩
    obtain ⟨hx,hy⟩ := (combine_iff _ _ _ _ _).mp hxy
    exact ⟨⟨i,hi,hx⟩,⟨j,hj,hy⟩⟩

/-- The exponential graph contains no three distinct points in arithmetic
progression. Doubling any candidate displacement already detects the obstruction. -/
private theorem exponential_obstruction :
    ¬ IsFiniteUnionBasicHitSets
      {n : Fin 2 → ℕ | ∃ m : ℕ, n 0 = 2 ^ m ∧ n 1 = m} := by
  rintro ⟨I,u,H,he⟩
  let B := I.sup (fun i => u i 0)
  let n : Fin 2 → ℕ := fun j => if j = 0 then 2^B else B
  have hn : n ∈ {n : Fin 2 → ℕ | ∃ m : ℕ, n 0 = 2^m ∧ n 1 = m} := ⟨B,rfl,rfl⟩
  rw [he] at hn
  obtain ⟨i,hi,hv⟩ := Set.mem_iUnion₂.mp hn
  obtain ⟨v,hv,ev⟩ := hv
  have graph (x : Fin 2 → ℕ) (hx : x ∈ BasicHitSet (u i) (H i)) : x 0 = 2^(x 1) := by
    have hmem : x ∈ ⋃ j ∈ I, BasicHitSet (u j) (H j) := Set.mem_iUnion₂.mpr ⟨i,hi,hx⟩
    rw [← he] at hmem
    obtain ⟨m,hm,hm'⟩ := hmem
    rw [hm',hm]
  have h0 := graph (u i) ⟨0,(H i).zero_mem,fun _ => rfl⟩
  have h1 := graph n ⟨v,hv,ev⟩
  have h2 := graph (fun j => u i j + (v j + v j)) (by
    refine ⟨fun j => v j + v j, ?_, fun _ => rfl⟩
    simp only [Int.natCast_add]
    exact (H i).add_mem hv hv)
  rw [ev 0, ev 1, pow_add, ← h0] at h1
  rw [pow_add, ← h0, pow_add] at h2
  have eq : (u i 0 + v 0)^2 = u i 0 * (u i 0 + (v 0 + v 0)) := by
    rw [h1,h2]
    ring
  have hv0 : v 0 = 0 := by nlinarith
  have hbound : u i 0 ≤ B := Finset.le_sup (f := fun j => u j 0) hi
  have hn0 : 2^B = u i 0 + v 0 := ev 0
  have hg : B < 2^B := Nat.lt_two_pow_self
  omega

private theorem affine_origin :
    ∀ (G : Type) [AddCommGroup G] (φ : G →+ G) (b : G),
      Function.Surjective (fun x => φ x - x) →
      ∃ x₀ : G, ∀ x : G, φ (x + x₀) + b = φ x + x₀ := by
  intro G _ φ b hs
  obtain ⟨x₀,hx⟩ := hs (-b)
  change φ x₀ - x₀ = -b at hx
  refine ⟨x₀,fun x => ?_⟩
  rw [map_add, add_assoc, eq_add_of_sub_eq hx, add_comm (-b), add_assoc, neg_add_cancel, add_zero]

private theorem matrix_order :
    ∀ (R : Type) [CommRing R] [Fintype R] (m : ℕ)
      (T : Matrix.GeneralLinearGroup (Fin m) R),
      ∃ q : ℕ, 1 ≤ q ∧ T ^ q = 1 := by
  intro R _ _ m T
  exact ⟨orderOf T, orderOf_pos T, pow_orderOf_eq_one T⟩

private theorem radius :
    ∀ p : ℕ, Nat.Prime p → 2 < p →
      ((p : ℝ) ^ (-1 : ℝ)) < ((p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) := by
  intro p _ hp
  have hp' : (2 : ℝ) < p := by exact_mod_cast hp
  exact Real.rpow_lt_rpow_of_exponent_lt (by linarith)
    ((lt_div_iff₀ (by linarith : (0 : ℝ) < p - 1)).mpr (by linarith))

/-- Canonical heights, finite test sets, periodicity and orbit-time algebra. -/
public theorem proof_sec_8_and_9_heights_finiteness_and_dml_structure :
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
  ⟨canonical_height, mixed_heights, bezout_finite, comparable_escape, comparable_sequence,
    residual_box, point_test, diagonal_test, product_test, exponential_obstruction,
    affine_origin, matrix_order, radius⟩

end CurveDML
