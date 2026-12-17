-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Proofs: Lemma 4.1, Equations (8)–(9), Postcritical Finiteness, and Exceptional Sets

Proves the unconditional pure-Mathlib core engine
`CurveDML.proof_lem_4_1_determinism_four_point_bound_and_postcritical_finiteness`:
1. Quantitative concentration bound `8 d^{L+k} M₀^2 ∑ d^{-(n-i)}` on conditional length
   disagreement;
2. Almost-sure constancy of monotone bounded integer limits from subsequential convergence
   in probability;
3. The four-point bound `|W| ≤ 4` from Equation (8);
4. Finiteness of critical forward orbits and postcritical set `P` from Equation (9);
5. Bijectivity, total ramification `e = d`, and periodicity of finite backward-invariant
   (exceptional) sets.
-/

public section

open scoped BigOperators

namespace CurveDML

private lemma lem_4_1_concentration :
    ∀ (d n L k M₀ : ℕ) (hkl : k ≤ L) (hLn : L ≤ n)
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
            ∑ i : Fin k, (1 : ℝ) / ((d : ℝ) ^ (n - i.1)) := by
  intro d n L k M₀ hkl hLn J l good goodVal hd hM₀ hDS hl hgoodVal hmass hdep hdisc pL
  have hkn : k ≤ n := Nat.le_trans hkl hLn
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M₀ : ℝ) := by positivity
  let u₀ : TreeSheet d n := fun i =>
    if hi : i.1 < L then pL ⟨i.1, hi⟩ else ⟨0, by omega⟩
  have hu₀_pref : takePrefix hLn u₀ = pL := by
    funext i
    simp [takePrefix, u₀, i.2]
  let mass : TreeSheet d k → ℝ := fun w =>
    ∑ v ∈ Finset.univ.filter (fun v : TreeSheet d n => takePrefix hkn v = w), J u₀ v
  have hgood_card : (good.card : ℝ) ≤ (d : ℝ) ^ k := by
    have h1 : good.card ≤ Fintype.card (TreeSheet d k) := Finset.card_le_univ good
    have h2 : Fintype.card (TreeSheet d k) = d ^ k := by
      simp [TreeSheet]
    exact_mod_cast (h2 ▸ h1)
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hdpos k
  have hex_w : ∃ w₀ ∈ good, (1 : ℝ) / (2 * (d : ℝ) ^ k) ≤ mass w₀ := by
    by_contra hall
    push Not at hall
    have hsum_lt : ∑ w ∈ good, mass w < (1 / 2 : ℝ) := by
      by_cases hne : good.Nonempty
      · calc
          ∑ w ∈ good, mass w < ∑ _w ∈ good, ((1 : ℝ) / (2 * (d : ℝ) ^ k)) :=
            Finset.sum_lt_sum_of_nonempty hne (fun w hw => hall w hw)
          _ = (good.card : ℝ) * ((1 : ℝ) / (2 * (d : ℝ) ^ k)) := by simp
          _ ≤ ((d : ℝ) ^ k) * ((1 : ℝ) / (2 * (d : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_right hgood_card (by positivity)
          _ = (1 / 2 : ℝ) := by field_simp
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        norm_num
    linarith [hmass u₀]
  obtain ⟨w₀, hw₀_mem, hw₀_mass⟩ := hex_w
  have hv₀_ex : ∃ v₀ : TreeSheet d n, takePrefix hkn v₀ = w₀ := by
    by_contra hno
    push Not at hno
    have hfilt_empty :
        Finset.univ.filter (fun v : TreeSheet d n => takePrefix hkn v = w₀) = ∅ := by
      ext v; simp [hno v]
    have hm0 : mass w₀ = 0 := by simp [mass, hfilt_empty]
    have hpos : (0 : ℝ) < (1 : ℝ) / (2 * (d : ℝ) ^ k) := by positivity
    linarith
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  let ℓ₀ := goodVal w₀
  have hℓ₀_eq : l v₀ = ℓ₀ := by
    have := hgoodVal v₀ (hv₀ ▸ hw₀_mem)
    simpa [hv₀, ℓ₀] using this
  have hℓ₀_bd : 1 ≤ ℓ₀ ∧ ℓ₀ ≤ M₀ := hℓ₀_eq ▸ hl v₀
  refine ⟨ℓ₀, hℓ₀_bd.1, hℓ₀_bd.2, ?_⟩
  let Bad := Finset.univ.filter (fun u : TreeSheet d n => takePrefix hLn u = pL ∧ l u ≠ ℓ₀)
  have hgap : ∀ a b : ℕ, 1 ≤ a → a ≤ M₀ → 1 ≤ b → b ≤ M₀ → a ≠ b →
      (1 : ℝ) / ((M₀ : ℝ) ^ 2) ≤ |(1 : ℝ) / (a : ℝ) - (1 : ℝ) / (b : ℝ)| := by
    intro a b ha1 haM hb1 hbM hne
    have hapos : (0 : ℝ) < (a : ℝ) := by positivity
    have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    have hdiff_ge : (1 : ℝ) ≤ |(b : ℝ) - (a : ℝ)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
        rw [abs_of_neg (by linarith)]; linarith
    have hab_le : (a : ℝ) * (b : ℝ) ≤ (M₀ : ℝ) ^ 2 := by
      have haR : (a : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast haM
      have hbR : (b : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hbM
      rw [sq]
      exact mul_le_mul haR hbR hbpos.le hMpos.le
    have hEq : |(1 : ℝ) / (a : ℝ) - (1 : ℝ) / (b : ℝ)| =
        |(b : ℝ) - (a : ℝ)| / ((a : ℝ) * (b : ℝ)) := by
      rw [div_sub_div _ _ hapos.ne' hbpos.ne', one_mul, mul_one, abs_div,
          abs_of_pos (mul_pos hapos hbpos)]
    rw [hEq, div_le_div_iff₀ (pow_pos hMpos 2) (mul_pos hapos hbpos)]
    calc
      1 * ((a : ℝ) * (b : ℝ)) = (a : ℝ) * (b : ℝ) := one_mul _
      _ ≤ (M₀ : ℝ) ^ 2 := hab_le
      _ = 1 * (M₀ : ℝ) ^ 2 := (one_mul _).symm
      _ ≤ |(b : ℝ) - (a : ℝ)| * (M₀ : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hdiff_ge (sq_nonneg _)
  have hrow_lower : ∀ u ∈ Bad,
      (1 : ℝ) / (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2) ≤
        ∑ v : TreeSheet d n, J u v * |(1 : ℝ) / (l u : ℝ) - (1 : ℝ) / (l v : ℝ)| := by
    intro u hu
    obtain ⟨_, huL, hune⟩ := Finset.mem_filter.mp hu
    let Fw := Finset.univ.filter (fun v : TreeSheet d n => takePrefix hkn v = w₀)
    have hsum1 :
        ∑ v ∈ Fw, J u v * |(1 : ℝ) / (l u : ℝ) - (1 : ℝ) / (l v : ℝ)| ≤
        ∑ v : TreeSheet d n, J u v * |(1 : ℝ) / (l u : ℝ) - (1 : ℝ) / (l v : ℝ)| :=
      Finset.sum_le_univ_sum_of_nonneg (fun v => mul_nonneg (hDS.1.1 u v) (abs_nonneg _))
    have hsum2 :
        (∑ v ∈ Fw, J u v) * ((1 : ℝ) / ((M₀ : ℝ) ^ 2)) ≤
        ∑ v ∈ Fw, J u v * |(1 : ℝ) / (l u : ℝ) - (1 : ℝ) / (l v : ℝ)| := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun v hv => ?_)
      have hv_pref : takePrefix hkn v = w₀ := (Finset.mem_filter.mp hv).2
      have hlv : l v = ℓ₀ := by
        have := hgoodVal v (hv_pref ▸ hw₀_mem)
        simpa [hv_pref, ℓ₀] using this
      rw [hlv]
      exact mul_le_mul_of_nonneg_left
        (hgap (l u) ℓ₀ (hl u).1 (hl u).2 hℓ₀_bd.1 hℓ₀_bd.2 hune)
        (hDS.1.1 u v)
    have hmass_u : ∑ v ∈ Fw, J u v = mass w₀ := hdep u u₀ w₀ (huL.trans hu₀_pref.symm)
    have hmul : (1 : ℝ) / (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2) ≤
        mass w₀ * ((1 : ℝ) / ((M₀ : ℝ) ^ 2)) := by
      calc
        (1 : ℝ) / (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2)
            = ((1 : ℝ) / (2 * (d : ℝ) ^ k)) * ((1 : ℝ) / ((M₀ : ℝ) ^ 2)) := by ring
        _ ≤ mass w₀ * ((1 : ℝ) / ((M₀ : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hw₀_mass (by positivity)
    rw [hmass_u] at hsum2
    linarith [hsum1, hsum2, hmul]
  have htot_lower :
      (Bad.card : ℝ) * ((1 : ℝ) / (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2)) ≤
      ∑ u : TreeSheet d n, ∑ v : TreeSheet d n,
        J u v * |(1 : ℝ) / (l u : ℝ) - (1 : ℝ) / (l v : ℝ)| := by
    calc
      (Bad.card : ℝ) * ((1 : ℝ) / (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2))
          = ∑ _u ∈ Bad, ((1 : ℝ) / (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2)) := by simp
      _ ≤ ∑ u ∈ Bad, ∑ v : TreeSheet d n,
            J u v * |(1 : ℝ) / (l u : ℝ) - (1 : ℝ) / (l v : ℝ)| :=
            Finset.sum_le_sum hrow_lower
      _ ≤ ∑ u : TreeSheet d n, ∑ v : TreeSheet d n,
            J u v * |(1 : ℝ) / (l u : ℝ) - (1 : ℝ) / (l v : ℝ)| :=
            Finset.sum_le_univ_sum_of_nonneg (fun u =>
              Finset.sum_nonneg (fun v _ => mul_nonneg (hDS.1.1 u v) (abs_nonneg _)))
  have hcard_Tn : (Fintype.card (TreeSheet d n) : ℝ) = (d : ℝ) ^ n := by
    have : Fintype.card (TreeSheet d n) = d ^ n := by simp [TreeSheet]
    exact_mod_cast this
  have hdn_pos : (0 : ℝ) < (d : ℝ) ^ n := pow_pos hdpos n
  have hdnL_pos : (0 : ℝ) < (d : ℝ) ^ (n - L) := pow_pos hdpos (n - L)
  have hdL_pos : (0 : ℝ) < (d : ℝ) ^ L := pow_pos hdpos L
  have hdisc' :
      (∑ u : TreeSheet d n, ∑ v : TreeSheet d n,
        J u v * |(1 : ℝ) / (l u : ℝ) - (1 : ℝ) / (l v : ℝ)|) ≤
      (d : ℝ) ^ n * (4 * ∑ i : Fin k, (1 : ℝ) / ((d : ℝ) ^ (n - i.1))) := by
    unfold expectedDiscrepancy at hdisc
    rw [hcard_Tn, div_le_iff₀ hdn_pos] at hdisc
    linarith
  have hcomb :
      (Bad.card : ℝ) * ((1 : ℝ) / (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2)) ≤
      (d : ℝ) ^ n * (4 * ∑ i : Fin k, (1 : ℝ) / ((d : ℝ) ^ (n - i.1))) :=
    htot_lower.trans hdisc'
  rw [div_le_iff₀ hdnL_pos]
  have hpow_n : (d : ℝ) ^ n = (d : ℝ) ^ L * (d : ℝ) ^ (n - L) := by
    rw [← pow_add, Nat.add_sub_of_le hLn]
  have hpow_Lk : (d : ℝ) ^ (L + k) = (d : ℝ) ^ L * (d : ℝ) ^ k := pow_add _ _ _
  have hmul_pos : (0 : ℝ) < 2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2 := by positivity
  have hstep := mul_le_mul_of_nonneg_right hcomb hmul_pos.le
  have hlhs :
      (Bad.card : ℝ) * ((1 : ℝ) / (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2)) *
        (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2) = (Bad.card : ℝ) := by
    field_simp
  rw [hlhs, hpow_n] at hstep
  calc
    (Bad.card : ℝ) ≤
        (d : ℝ) ^ L * (d : ℝ) ^ (n - L) * (4 * ∑ i : Fin k, (1 : ℝ) / ((d : ℝ) ^ (n - i.1))) *
          (2 * (d : ℝ) ^ k * (M₀ : ℝ) ^ 2) := hstep
    _ = 8 * ((d : ℝ) ^ L * (d : ℝ) ^ k) * (M₀ : ℝ) ^ 2 *
          (∑ i : Fin k, (1 : ℝ) / ((d : ℝ) ^ (n - i.1))) * (d : ℝ) ^ (n - L) := by ring
    _ = 8 * ((d : ℝ) ^ (L + k)) * ((M₀ : ℝ) ^ 2) *
          (∑ i : Fin k, (1 : ℝ) / ((d : ℝ) ^ (n - i.1))) * (d : ℝ) ^ (n - L) := by rw [hpow_Lk]

private lemma prob_mono {Ω : Type*} (P : FinitelyAdditiveProb Ω) {E F : Set Ω} (h : E ⊆ F) :
    P.μ E ≤ P.μ F := by
  have hdisj : Disjoint E (F \ E) := disjoint_sdiff_self_right
  have hunion : E ∪ (F \ E) = F := Set.union_sdiff_cancel h
  have hadd := P.add_disjoint E (F \ E) hdisj
  rw [hunion] at hadd
  linarith [P.nonneg (F \ E)]

private lemma prob_union_le {Ω : Type*} (P : FinitelyAdditiveProb Ω) (E F : Set Ω) :
    P.μ (E ∪ F) ≤ P.μ E + P.μ F := by
  have hdisj : Disjoint E (F \ E) := disjoint_sdiff_self_right
  have hunion : E ∪ (F \ E) = E ∪ F := Set.union_sdiff_self
  have hadd := P.add_disjoint E (F \ E) hdisj
  rw [hunion] at hadd
  have hle : P.μ (F \ E) ≤ P.μ F := prob_mono P Set.sdiff_subset
  linarith

private lemma prob_compl {Ω : Type*} (P : FinitelyAdditiveProb Ω) (E : Set Ω) :
    P.μ Eᶜ = 1 - P.μ E := by
  have hadd := P.add_disjoint E Eᶜ disjoint_compl_right
  rw [Set.union_compl_self, P.univ_eq_one] at hadd
  linarith

private lemma monotone_bounded_limit_const :
    ∀ (Ω : Type) (P : FinitelyAdditiveProb Ω)
      (_hcont : ∀ A : ℕ → Set Ω, Monotone A →
        ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, P.μ (⋃ m, A m) - P.μ (A n) < ε)
      (R : ℕ → Ω → ℕ) (M₀ ℓ₀ : ℕ) (sub : ℕ → ℕ),
      (∀ j ω, 1 ≤ R j ω ∧ R j ω ≤ M₀) →
      (∀ j ω, R j ω ≤ R (j + 1) ω) →
      (∀ B, ∃ m₀, ∀ m ≥ m₀, B ≤ sub m) →
      (∀ ε : ℝ, 0 < ε → ∃ m₀, ∀ m ≥ m₀, P.μ {ω | R (sub m) ω ≠ ℓ₀} < ε) →
      ∃ R_inf : Ω → ℕ,
        (∀ ω, ∃ j₀, ∀ j ≥ j₀, R j ω = R_inf ω) ∧
        P.μ {ω | R_inf ω = ℓ₀} = 1 := by
  intro Ω P hcont R M₀ ℓ₀ sub hbd hmono hsub hconv
  have hstab : ∀ ω : Ω, ∃ j₀, ∀ j ≥ j₀, R j ω = R j₀ ω := by
    intro ω
    have hle : ∀ a b, a ≤ b → R a ω ≤ R b ω := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp
      | succ d ih => exact (ih (Nat.le_add_right a d)).trans (hmono (a + d) ω)
    have hne : (Set.range (fun j => R j ω)).Nonempty := ⟨R 0 ω, 0, rfl⟩
    have hbdd : BddAbove (Set.range (fun j => R j ω)) :=
      ⟨M₀, by rintro _ ⟨j, rfl⟩; exact (hbd j ω).2⟩
    obtain ⟨j₀, hj₀⟩ := Nat.sSup_mem hne hbdd
    refine ⟨j₀, fun j hj => ?_⟩
    have h1 : R j₀ ω ≤ R j ω := hle j₀ j hj
    have h2 : R j ω ≤ sSup (Set.range (fun i => R i ω)) := le_csSup hbdd ⟨j, rfl⟩
    have hj₀' : R j₀ ω = sSup (Set.range (fun i => R i ω)) := hj₀
    omega
  let R_inf : Ω → ℕ := fun ω => R (Classical.choose (hstab ω)) ω
  have hR_inf : ∀ ω, ∃ j₀, ∀ j ≥ j₀, R j ω = R_inf ω :=
    fun ω => ⟨Classical.choose (hstab ω), Classical.choose_spec (hstab ω)⟩
  refine ⟨R_inf, hR_inf, ?_⟩
  let A : ℕ → Set Ω := fun N => {ω | ∀ j ≥ N, R j ω = R_inf ω}
  have hA_mono : Monotone A := by
    intro m₁ m₂ hm ω hω j hj
    exact hω j (hm.trans hj)
  have hA_union : (⋃ m, A m) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hR_inf ω
  have hbad_zero : P.μ {ω | R_inf ω ≠ ℓ₀} = 0 := by
    apply le_antisymm _ (P.nonneg _)
    by_contra hpos
    push Not at hpos
    set ε := P.μ {ω | R_inf ω ≠ ℓ₀}
    obtain ⟨N, hN⟩ := hcont A hA_mono (ε / 2) (by linarith)
    obtain ⟨m₁, hm₁⟩ := hsub N
    obtain ⟨m₂, hm₂⟩ := hconv (ε / 2) (by linarith)
    let m := max m₁ m₂
    have hmN : N ≤ sub m := hm₁ m (le_max_left _ _)
    have hm_err : P.μ {ω | R (sub m) ω ≠ ℓ₀} < ε / 2 := hm₂ m (le_max_right _ _)
    have hAN_err : P.μ (A N)ᶜ < ε / 2 := by
      have h1 := hN N le_rfl
      rw [hA_union, P.univ_eq_one] at h1
      rw [prob_compl P (A N)]
      exact h1
    have hsub_bad : {ω | R_inf ω ≠ ℓ₀} ⊆ (A N)ᶜ ∪ {ω | R (sub m) ω ≠ ℓ₀} := by
      intro ω hω
      by_cases hmem : ω ∈ A N
      · right
        change R (sub m) ω ≠ ℓ₀
        rw [hmem (sub m) hmN]
        exact hω
      · left
        exact hmem
    have hle : ε ≤ P.μ (A N)ᶜ + P.μ {ω | R (sub m) ω ≠ ℓ₀} :=
      (prob_mono P hsub_bad).trans (prob_union_le P _ _)
    linarith
  have hcompl : ({ω | R_inf ω = ℓ₀} : Set Ω)ᶜ = {ω | R_inf ω ≠ ℓ₀} := by
    ext ω; simp
  have h1 := prob_compl P {ω | R_inf ω = ℓ₀}
  rw [hcompl, hbad_zero] at h1
  linarith

private lemma exceptional_set_bijective :
    ∀ (X : Type) [DecidableEq X] (f : X → X) (e : X → ℕ) (d : ℕ)
      (fib : X → Finset X) (E : Finset X),
      2 ≤ d → E.Nonempty →
      (∀ z, 1 ≤ e z) →
      (∀ w z, z ∈ fib w ↔ f z = w) →
      (∀ w, ∑ z ∈ fib w, e z = d) →
      (∀ z, f z ∈ E → z ∈ E) →
      Set.BijOn f (E : Set X) (E : Set X) ∧
      (∀ z ∈ E, e z = d) ∧
      (∀ z ∈ E, ∃ p : ℕ, 1 ≤ p ∧ f^[p] z = z) := by
  intro X _ f e d fib E hd hEne he hfib hsum hback
  have hfib_sub : ∀ w ∈ E, fib w ⊆ E := by
    intro w hw z hz
    exact hback z ((hfib w z).mp hz ▸ hw)
  have hfib_pos : ∀ w, 1 ≤ (fib w).card := by
    intro w
    by_contra hlt
    have h0 : (fib w).card = 0 := by omega
    have hemp : fib w = ∅ := Finset.card_eq_zero.mp h0
    have hs := hsum w
    rw [hemp, Finset.sum_empty] at hs
    omega
  have hdisj : (E : Set X).PairwiseDisjoint fib := by
    intro w₁ _ w₂ _ hne
    show Disjoint (fib w₁) (fib w₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    exact hne (((hfib w₁ z).mp hz₁).symm.trans ((hfib w₂ z).mp hz₂))
  have hbi_sub : E.biUnion fib ⊆ E := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hz
    exact hfib_sub w hw hzw
  have hcard_le : ∑ w ∈ E, (fib w).card ≤ E.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hbi_sub
  have hcard_ge : E.card ≤ ∑ w ∈ E, (fib w).card := by
    calc
      E.card = ∑ _w ∈ E, 1 := by simp
      _ ≤ ∑ w ∈ E, (fib w).card := Finset.sum_le_sum (fun w _ => hfib_pos w)
  have hcard_eq : ∑ w ∈ E, (fib w).card = E.card := le_antisymm hcard_le hcard_ge
  have hfib_one : ∀ w ∈ E, (fib w).card = 1 := by
    intro w hw
    by_contra hne
    have hgt : 1 < (fib w).card := lt_of_le_of_ne (hfib_pos w) (Ne.symm hne)
    have hlt : ∑ u ∈ E, 1 < ∑ u ∈ E, (fib u).card :=
      Finset.sum_lt_sum (fun u _ => hfib_pos u) ⟨w, hw, hgt⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
    omega
  have hbi_eq : E.biUnion fib = E := Finset.eq_of_subset_of_card_le hbi_sub (by
    rw [Finset.card_biUnion hdisj, hcard_eq])
  have hmaps : Set.MapsTo f (E : Set X) (E : Set X) := by
    intro z hz
    have hz' : z ∈ E.biUnion fib := hbi_eq.symm ▸ hz
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hz'
    have hfz : f z = w := (hfib w z).mp hzw
    simpa [hfz] using hw
  have hinj : Set.InjOn f (E : Set X) := by
    intro z₁ hz₁ z₂ hz₂ hfEq
    have hw : f z₁ ∈ E := hmaps hz₁
    have h1 : z₁ ∈ fib (f z₁) := (hfib (f z₁) z₁).mpr rfl
    have h2 : z₂ ∈ fib (f z₁) := (hfib (f z₁) z₂).mpr hfEq.symm
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hfib_one (f z₁) hw)
    rw [hu, Finset.mem_singleton] at h1 h2
    exact h1.trans h2.symm
  have hsurj : Set.SurjOn f (E : Set X) (E : Set X) := by
    intro w hw
    have hpos : 0 < (fib w).card := by have := hfib_pos w; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    exact ⟨z, hfib_sub w hw hz, (hfib w z).mp hz⟩
  have hbij : Set.BijOn f (E : Set X) (E : Set X) := ⟨hmaps, hinj, hsurj⟩
  refine ⟨hbij, ?_, ?_⟩
  · intro z hz
    have hw : f z ∈ E := hmaps hz
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hfib_one (f z) hw)
    have hzu : z = u := by
      have hmem : z ∈ fib (f z) := (hfib (f z) z).mpr rfl
      rw [hu, Finset.mem_singleton] at hmem
      exact hmem
    have hs := hsum (f z)
    rw [hu, Finset.sum_singleton, ← hzu] at hs
    exact hs
  · intro z hz
    have hiter_mem : ∀ k : ℕ, f^[k] z ∈ E := by
      intro k
      induction k with
      | zero => exact hz
      | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps ih
    let g : Fin (E.card + 1) → E := fun k => ⟨f^[k.1] z, hiter_mem k.1⟩
    have hnot_inj : ¬ Function.Injective g := by
      intro hg
      have hle := Fintype.card_le_of_injective g hg
      simp only [Fintype.card_fin, Fintype.card_coe] at hle
      omega
    obtain ⟨a, b, hab_eq, hab_ne⟩ : ∃ a b : Fin (E.card + 1), g a = g b ∧ a ≠ b := by
      by_contra hall
      push Not at hall
      exact hnot_inj (fun a b h => hall a b h)
    have hval : f^[a.1] z = f^[b.1] z := congrArg Subtype.val hab_eq
    have hcancel : ∀ k x y, x ∈ E → y ∈ E → f^[k] x = f^[k] y → x = y := by
      intro k
      induction k with
      | zero => intro x y _ _ h; exact h
      | succ k ih =>
        intro x y hx hy h
        have hx' : f x ∈ E := hmaps hx
        have hy' : f y ∈ E := hmaps hy
        have h' : f^[k] (f x) = f^[k] (f y) := by
          simpa [Function.iterate_succ_apply] using h
        exact hinj hx hy (ih (f x) (f y) hx' hy' h')
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
    · refine ⟨b.1 - a.1, by omega, ?_⟩
      have h1 : f^[a.1] (f^[b.1 - a.1] z) = f^[a.1] z := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        exact hval.symm
      exact hcancel a.1 (f^[b.1 - a.1] z) z (hiter_mem _) hz h1
    · refine ⟨a.1 - b.1, by omega, ?_⟩
      have h1 : f^[b.1] (f^[a.1 - b.1] z) = f^[b.1] z := by
        rw [← Function.iterate_add_apply, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        exact hval
      exact hcancel b.1 (f^[a.1 - b.1] z) z (hiter_mem _) hz h1

/-- Complete unconditional proof of Section 4 (Lemma 4.1, Equations (8)–(9), and exceptional sets). -/
theorem proof_lem_4_1_determinism_four_point_bound_and_postcritical_finiteness :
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
      (_hcont : ∀ A : ℕ → Set Ω, Monotone A →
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
      (∀ z ∈ E, ∃ p : ℕ, 1 ≤ p ∧ f^[p] z = z)) := by
  refine ⟨lem_4_1_concentration, monotone_bounded_limit_const, ?_, ?_, exceptional_set_bijective⟩
  · intro X W ν d hd hν hbd
    by_contra hgt
    have hge5 : (5 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast (show 5 ≤ W.card by omega)
    obtain ⟨j, hj⟩ := hbd (1 / 20 : ℝ) (by norm_num)
    have hterm : ∀ w ∈ W, (9 / 20 : ℝ) ≤ (1 : ℝ) - (1 : ℝ) / (ν w : ℝ) - (1 / 20 : ℝ) := by
      intro w hw
      have h2 : (2 : ℝ) ≤ (ν w : ℝ) := by exact_mod_cast hν w hw
      have hinv : (1 : ℝ) / (ν w : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have hsum_ge : (W.card : ℝ) * (9 / 20 : ℝ) ≤
        ∑ w ∈ W, ((1 : ℝ) - (1 : ℝ) / (ν w : ℝ) - (1 / 20 : ℝ)) := by
      calc
        (W.card : ℝ) * (9 / 20 : ℝ) = ∑ _w ∈ W, (9 / 20 : ℝ) := by simp
        _ ≤ ∑ w ∈ W, ((1 : ℝ) - (1 : ℝ) / (ν w : ℝ) - (1 / 20 : ℝ)) := Finset.sum_le_sum hterm
    have hdj_pos : (0 : ℝ) < 2 / ((d : ℝ) ^ j) := by positivity
    linarith
  · intro X f U ν e hU hν1 hνeq hfin
    have hcrit_fin : ∀ c ∈ U, 2 ≤ e c → Set.Finite {y : X | ∃ m : ℕ, 1 ≤ m ∧ f^[m] c = y} := by
      intro c hc hec
      refine hfin.subset ?_
      rintro y ⟨m, hm, rfl⟩
      have hind : ∀ k : ℕ, f^[k + 1] c ∈ U ∧ 1 < ν (f^[k + 1] c) := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.zero_add, Function.iterate_one]
          refine ⟨hU c hc, ?_⟩
          rw [hνeq c hc]
          have := hν1 c hc
          nlinarith
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          refine ⟨hU _ ih.1, ?_⟩
          rw [hνeq _ ih.1]
          have hpos : 1 ≤ ν (f (f^[k + 1] c)) := hν1 _ (hU _ ih.1)
          rw [hνeq _ ih.1] at hpos
          have hepos : 1 ≤ e (f^[k + 1] c) := by
            by_contra h0
            have : e (f^[k + 1] c) = 0 := by omega
            rw [this, zero_mul] at hpos
            omega
          nlinarith [ih.2]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      exact hind k
    refine ⟨hcrit_fin, fun Crit hCrit => ?_⟩
    exact Crit.finite_toSet.biUnion (fun c hc => hcrit_fin c (hCrit c hc).1 (hCrit c hc).2)

end CurveDML
