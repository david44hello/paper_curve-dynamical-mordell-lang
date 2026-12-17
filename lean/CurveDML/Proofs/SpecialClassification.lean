-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 6 Proofs: Orbifold `χ = 0` Forcing, Monomial Conjugacy, and Signed Chebyshev Classification

Proves the unconditional pure-Mathlib core engine
`CurveDML.proof_sec_6_special_classification_monomial_and_signed_chebyshev`:
1. Orbifold Euler characteristic vanishing `(d - 1) χ = 0 → χ = 0` from Equation (13);
2. Monomial scaling conjugacy removing any nonzero coefficient `c ∈ ℂ×` from `c z^{±d}`;
3. Even-multiplicity square factorization `f(X)^2 - 1 = (X^2 - 1) g(X)^2` over `ℂ[X]`;
4. Laurent-unit classification `f^2 - 1 = (X^2 - 1) g^2 → f = ±T_d`.
-/

public section

open scoped BigOperators
open Polynomial LaurentPolynomial

namespace CurveDML

private lemma multiset_halve_of_even_count {α : Type*} [DecidableEq α]
    (M : Multiset α) (h : ∀ a, Even (M.count a)) :
    ∃ H : Multiset α, M = H + H := by
  refine ⟨M.toFinset.sum (fun a => Multiset.replicate (M.count a / 2) a), ?_⟩
  ext a
  rw [Multiset.count_add, Multiset.count_sum']
  simp only [Multiset.count_replicate]
  by_cases ha : a ∈ M.toFinset
  · rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      obtain ⟨k, hk⟩ := h a
      omega
    · intro b _ hba
      rw [ite_eq_right_iff]
      intro hEq
      exact absurd hEq hba
    · intro hnot
      exact absurd ha hnot
  · have hzero : M.count a = 0 := Multiset.count_eq_zero.mpr (by simpa using ha)
    rw [Finset.sum_eq_zero]
    · omega
    · intro b hb
      have hba : b ≠ a := fun hEq => ha (hEq ▸ hb)
      rw [ite_eq_right_iff]
      intro hEq
      exact absurd hEq hba

private lemma square_factorization_complex (f : Polynomial ℂ)
    (hdeg : 2 ≤ f.natDegree)
    (h1 : f.eval 1 ^ 2 = 1)
    (hm1 : f.eval (-1) ^ 2 = 1)
    (hodd1 : Odd ((f ^ 2 - 1).rootMultiplicity 1))
    (hoddm1 : Odd ((f ^ 2 - 1).rootMultiplicity (-1)))
    (heven : ∀ z : ℂ, z ≠ 1 → z ≠ -1 → Even ((f ^ 2 - 1).rootMultiplicity z)) :
    ∃ g : Polynomial ℂ, f ^ 2 - 1 = (Polynomial.X ^ 2 - 1) * g ^ 2 := by
  classical
  set p : Polynomial ℂ := f ^ 2 - 1
  have hp_ne : p ≠ 0 := by
    intro h0
    have hpow : f ^ 2 = 1 := sub_eq_zero.mp h0
    have hdeg2 : (f ^ 2).natDegree = 2 * f.natDegree := Polynomial.natDegree_pow f 2
    rw [hpow, Polynomial.natDegree_one] at hdeg2
    omega
  have h1_mem : (1 : ℂ) ∈ p.roots := by
    rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_one, h1, sub_self]
  have hm1_mem : (-1 : ℂ) ∈ p.roots := by
    rw [Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_one, hm1, sub_self]
  have h1_ne_m1 : (1 : ℂ) ≠ -1 := by norm_num
  have hm1_mem' : (-1 : ℂ) ∈ p.roots.erase 1 :=
    (Multiset.mem_erase_of_ne h1_ne_m1.symm).mpr hm1_mem
  set M : Multiset ℂ := (p.roots.erase 1).erase (-1)
  have hroots_eq : p.roots = 1 ::ₘ (-1) ::ₘ M := by
    have hA : p.roots = 1 ::ₘ p.roots.erase 1 := (Multiset.cons_erase h1_mem).symm
    have hB : p.roots.erase 1 = (-1) ::ₘ M := (Multiset.cons_erase hm1_mem').symm
    rw [hA, hB]
  have hMeven : ∀ z : ℂ, Even (M.count z) := by
    intro z
    have hcnt : p.roots.count z = p.rootMultiplicity z := Polynomial.count_roots p
    by_cases hz1 : z = 1
    · subst hz1
      have : M.count 1 = p.roots.count 1 - 1 := by
        simp [M, Multiset.count_erase_of_ne h1_ne_m1, Multiset.count_erase_self]
      rw [this, hcnt]
      obtain ⟨k, hk⟩ := hodd1
      exact ⟨k, by omega⟩
    · by_cases hzm1 : z = -1
      · subst hzm1
        have : M.count (-1) = p.roots.count (-1) - 1 := by
          simp [M, Multiset.count_erase_self, Multiset.count_erase_of_ne h1_ne_m1.symm]
        rw [this, hcnt]
        obtain ⟨k, hk⟩ := hoddm1
        exact ⟨k, by omega⟩
      · have : M.count z = p.roots.count z := by
          simp [M, Multiset.count_erase_of_ne hzm1, Multiset.count_erase_of_ne hz1]
        rw [this, hcnt]
        exact heven z hz1 hzm1
  obtain ⟨H, hH⟩ := multiset_halve_of_even_count M hMeven
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq p.leadingCoeff (by omega : 0 < 2)
  refine ⟨Polynomial.C α * (H.map (fun a => Polynomial.X - Polynomial.C a)).prod, ?_⟩
  have hsplit := (IsAlgClosed.splits p).eq_prod_roots
  have hprod :
      (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod =
        (Polynomial.X ^ 2 - 1) *
          ((H.map (fun a => Polynomial.X - Polynomial.C a)).prod) ^ 2 := by
    rw [hroots_eq, hH]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_add, Multiset.prod_add,
      Polynomial.C_1, Polynomial.C_neg, sub_neg_eq_add, sq]
    ring
  calc
    p = Polynomial.C p.leadingCoeff * (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
        hsplit
    _ = Polynomial.C (α ^ 2) *
          ((Polynomial.X ^ 2 - 1) *
            ((H.map (fun a => Polynomial.X - Polynomial.C a)).prod) ^ 2) := by
        rw [hα, hprod]
    _ = (Polynomial.X ^ 2 - 1) *
          (Polynomial.C α * (H.map (fun a => Polynomial.X - Polynomial.C a)).prod) ^ 2 := by
        rw [map_pow]
        ring

private lemma coeff_C_mul (a : ℂ) (q : ℂ[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.C a * q).coeff k = a * q.coeff k := by
  rw [← LaurentPolynomial.smul_eq_C_mul]
  simp

private lemma coeff_add_apply (p q : ℂ[T;T⁻¹]) (k : ℤ) :
    (p + q).coeff k = p.coeff k + q.coeff k := by
  simp

private lemma coeff_C_mul_T (a : ℂ) (m k : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff k = if k = m then a else 0 := by
  rw [coeff_C_mul, LaurentPolynomial.T_apply]
  by_cases hk : k = m
  · subst hk; simp
  · have hne : m ≠ k := Ne.symm hk
    simp [hk, hne]

private lemma coeff_mul_T (q : ℂ[T;T⁻¹]) (s k : ℤ) :
    (q * LaurentPolynomial.T s).coeff k = q.coeff (k - s) := by
  induction q using LaurentPolynomial.induction_on' generalizing k with
  | C_mul_T m a =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, coeff_C_mul_T, coeff_C_mul_T]
    have hiff : k = m + s ↔ k - s = m := by omega
    simp [hiff]
  | add f g ihf ihg =>
    rw [add_mul, coeff_add_apply, coeff_add_apply, ihf k, ihg k]

private lemma exists_shift_toLaurent (w : ℂ[T;T⁻¹]) :
    ∃ (N : ℕ) (p : Polynomial ℂ), LaurentPolynomial.T (N : ℤ) * w = p.toLaurent := by
  induction w using LaurentPolynomial.induction_on' with
  | C_mul_T m a =>
    by_cases hm : 0 ≤ m
    · refine ⟨0, Polynomial.C a * Polynomial.X ^ m.toNat, ?_⟩
      simp only [Nat.cast_zero, LaurentPolynomial.T_zero, one_mul, map_mul,
        Polynomial.toLaurent_C, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow,
        mul_one, Int.toNat_of_nonneg hm]
    · refine ⟨(-m).toNat, Polynomial.C a, ?_⟩
      have hneg : 0 ≤ -m := by omega
      rw [Polynomial.toLaurent_C, mul_left_comm, ← LaurentPolynomial.T_add,
          Int.toNat_of_nonneg hneg, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
  | add f g ihf ihg =>
    obtain ⟨N₁, p₁, hp₁⟩ := ihf
    obtain ⟨N₂, p₂, hp₂⟩ := ihg
    refine ⟨N₁ + N₂, Polynomial.X ^ N₂ * p₁ + Polynomial.X ^ N₁ * p₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, Polynomial.toLaurent_X,
        LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_one, mul_one, ← hp₁, ← hp₂]
    push_cast
    rw [LaurentPolynomial.T_add]
    ring

private lemma poly_dvd_X_pow (p q : Polynomial ℂ) (K : ℕ) (h : p * q = Polynomial.X ^ K) :
    ∃ (c : ℂ) (a : ℕ), c ≠ 0 ∧ p = Polynomial.C c * Polynomial.X ^ a := by
  have hXK_ne : (Polynomial.X : Polynomial ℂ) ^ K ≠ 0 := pow_ne_zero K Polynomial.X_ne_zero
  have hp0 : p ≠ 0 := by intro h0; rw [h0, zero_mul] at h; exact hXK_ne h.symm
  have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at h; exact hXK_ne h.symm
  have hdeg : p.natDegree + q.natDegree = K := by
    have := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_mul hp0 hq0, Polynomial.natDegree_X_pow] at this
    exact this
  have hcoeff_lt : ∀ i < p.natDegree, p.coeff i = 0 := by
    by_contra hne
    push Not at hne
    have hne_s : (p.support).Nonempty := Polynomial.support_nonempty.mpr hp0
    have hne_q : (q.support).Nonempty := Polynomial.support_nonempty.mpr hq0
    set mp := p.support.min' hne_s
    set mq := q.support.min' hne_q
    obtain ⟨i₀, hi₀_lt, hi₀_ne⟩ := hne
    have hmp_le : mp ≤ i₀ := Finset.min'_le _ i₀ (Polynomial.mem_support_iff.mpr hi₀_ne)
    have hmp_lt : mp < p.natDegree := lt_of_le_of_lt hmp_le hi₀_lt
    have hmq_le : mq ≤ q.natDegree := Polynomial.le_natDegree_of_mem_supp mq (Finset.min'_mem _ hne_q)
    have hsum_lt : mp + mq < K := by omega
    have hmul_coeff : (p * q).coeff (mp + mq) = p.coeff mp * q.coeff mq := by
      rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (mp, mq)]
      · rintro ⟨a, b⟩ hab hpair
        have hab_sum : a + b = mp + mq := Finset.mem_antidiagonal.mp hab
        by_cases ha : a ∈ p.support
        · by_cases hb : b ∈ q.support
          · have h1 : mp ≤ a := Finset.min'_le _ a ha
            have h2 : mq ≤ b := Finset.min'_le _ b hb
            have : a = mp ∧ b = mq := by omega
            exact absurd (Prod.ext this.1 this.2) hpair
          · rw [Polynomial.notMem_support_iff.mp hb, mul_zero]
        · rw [Polynomial.notMem_support_iff.mp ha, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal (a := (mp, mq)).mpr rfl) hnot
    have hne0 : (p * q).coeff (mp + mq) ≠ 0 := by
      rw [hmul_coeff]
      exact mul_ne_zero (Polynomial.mem_support_iff.mp (Finset.min'_mem _ hne_s))
        (Polynomial.mem_support_iff.mp (Finset.min'_mem _ hne_q))
    rw [h, Polynomial.coeff_X_pow, ite_eq_right (by omega)] at hne0
    exact hne0 rfl
  refine ⟨p.leadingCoeff, p.natDegree, Polynomial.leadingCoeff_ne_zero.mpr hp0, ?_⟩
  ext i
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i = p.natDegree
  · subst hi; rw [ite_eq_left rfl]; rfl
  · rw [ite_eq_right hi]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact hcoeff_lt i hlt
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt hgt

private lemma laurent_unit_monomial (w w' : ℂ[T;T⁻¹]) (h : w * w' = 1) :
    ∃ (c : ℂ) (m : ℤ), c ≠ 0 ∧ w = LaurentPolynomial.C c * LaurentPolynomial.T m ∧
      w' = LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-m) := by
  obtain ⟨N, p, hp⟩ := exists_shift_toLaurent w
  obtain ⟨M, q, hq⟩ := exists_shift_toLaurent w'
  have hpq : p * q = Polynomial.X ^ (N + M) := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, ← hp, ← hq, map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]
    calc
      LaurentPolynomial.T (N : ℤ) * w * (LaurentPolynomial.T (M : ℤ) * w')
          = (LaurentPolynomial.T (N : ℤ) * LaurentPolynomial.T (M : ℤ)) * (w * w') := by ring
      _ = LaurentPolynomial.T ((N : ℤ) + (M : ℤ)) * 1 := by
            rw [← LaurentPolynomial.T_add, h]
      _ = LaurentPolynomial.T ((N + M : ℕ) : ℤ) := by push_cast; rw [mul_one]
  obtain ⟨c, a, hc, rfl⟩ := poly_dvd_X_pow p q (N + M) hpq
  have hw_eq : w = LaurentPolynomial.C c * LaurentPolynomial.T ((a : ℤ) - (N : ℤ)) := by
    have h1 : LaurentPolynomial.T (-(N : ℤ)) * (LaurentPolynomial.T (N : ℤ) * w) = w := by
      rw [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
    rw [← h1, hp, map_mul, Polynomial.toLaurent_C, map_pow, Polynomial.toLaurent_X,
        LaurentPolynomial.T_pow, mul_one]
    calc
      LaurentPolynomial.T (-(N : ℤ)) * (LaurentPolynomial.C c * LaurentPolynomial.T (a : ℤ))
          = LaurentPolynomial.C c * (LaurentPolynomial.T (a : ℤ) * LaurentPolynomial.T (-(N : ℤ))) := by
              ring
      _ = LaurentPolynomial.C c * LaurentPolynomial.T ((a : ℤ) - (N : ℤ)) := by
              rw [← LaurentPolynomial.T_sub]
  refine ⟨c, (a : ℤ) - (N : ℤ), hc, hw_eq, ?_⟩
  have hinv : (LaurentPolynomial.C c * LaurentPolynomial.T ((a : ℤ) - (N : ℤ))) *
      (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-((a : ℤ) - (N : ℤ)))) = 1 := by
    calc
      (LaurentPolynomial.C c * LaurentPolynomial.T ((a : ℤ) - (N : ℤ))) *
          (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-((a : ℤ) - (N : ℤ))))
          = (LaurentPolynomial.C c * LaurentPolynomial.C c⁻¹) *
            (LaurentPolynomial.T ((a : ℤ) - (N : ℤ)) * LaurentPolynomial.T (-((a : ℤ) - (N : ℤ)))) := by
              ring
      _ = LaurentPolynomial.C (c * c⁻¹) * LaurentPolynomial.T 0 := by
            rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel]
      _ = 1 := by rw [mul_inv_cancel₀ hc, map_one, LaurentPolynomial.T_zero, mul_one]
  calc
    w' = 1 * w' := (one_mul _).symm
    _ = (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-((a : ℤ) - (N : ℤ)))) *
          (LaurentPolynomial.C c * LaurentPolynomial.T ((a : ℤ) - (N : ℤ))) * w' := by
            rw [mul_comm (LaurentPolynomial.C c⁻¹ * _), hinv]
    _ = (LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-((a : ℤ) - (N : ℤ)))) * (w * w') := by
            rw [hw_eq, mul_assoc]
    _ = LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-((a : ℤ) - (N : ℤ))) := by rw [h, mul_one]

private noncomputable def laurentX : ℂ[T;T⁻¹] :=
  LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))

private noncomputable def laurentY : ℂ[T;T⁻¹] :=
  LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))

private lemma laurentC_ofNat (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : ℂ[T;T⁻¹]) = LaurentPolynomial.C (OfNat.ofNat n : ℂ) :=
  (map_ofNat LaurentPolynomial.C n).symm

private lemma laurentX_sq_sub_one : laurentX ^ 2 - 1 = laurentY ^ 2 := by
  unfold laurentX laurentY
  have h1 : (LaurentPolynomial.T 1 : ℂ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have h4 : (LaurentPolynomial.C (1 / 2 : ℂ)) ^ 2 * (4 : ℂ[T;T⁻¹]) = 1 := by
    rw [laurentC_ofNat 4, ← map_pow, ← map_mul]
    norm_num
  calc
    (LaurentPolynomial.C (1 / 2 : ℂ) * (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) ^ 2 - 1
        = (LaurentPolynomial.C (1 / 2 : ℂ)) ^ 2 *
            ((LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 2 +
              4 * (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1))) - 1 := by ring
    _ = (LaurentPolynomial.C (1 / 2 : ℂ)) ^ 2 *
          (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1)) ^ 2 +
          ((LaurentPolynomial.C (1 / 2 : ℂ)) ^ 2 * 4 - 1) := by rw [h1]; ring
    _ = (LaurentPolynomial.C (1 / 2 : ℂ) *
          (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))) ^ 2 := by rw [h4]; ring

private lemma aeval_laurentX_chebyshev (d : ℕ) :
    (2 : ℂ[T;T⁻¹]) * Polynomial.aeval laurentX (Polynomial.Chebyshev.T ℂ d) =
      LaurentPolynomial.T (d : ℤ) + LaurentPolynomial.T (-(d : ℤ)) := by
  have h2half : (2 : ℂ[T;T⁻¹]) * LaurentPolynomial.C (1 / 2 : ℂ) = 1 := by
    rw [laurentC_ofNat 2, ← map_mul]
    norm_num
  have h2x : (2 : ℂ[T;T⁻¹]) * laurentX = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
    unfold laurentX
    rw [← mul_assoc, h2half, one_mul]
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 =>
      simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, map_one, mul_one, neg_zero,
        LaurentPolynomial.T_zero]
      ring
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.aeval_X]
      exact h2x
    | d + 2 =>
      have hcast : (((d + 2 : ℕ) : ℤ)) = (d : ℤ) + 2 := by omega
      rw [hcast, Polynomial.Chebyshev.T_add_two]
      simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X]
      have ih1 : (2 : ℂ[T;T⁻¹]) * Polynomial.aeval laurentX (Polynomial.Chebyshev.T ℂ ((d : ℤ) + 1)) =
          LaurentPolynomial.T ((d : ℤ) + 1) + LaurentPolynomial.T (-((d : ℤ) + 1)) := by
        simpa [Nat.cast_add, Nat.cast_one] using ih (d + 1) (by omega)
      have ih0 := ih d (by omega)
      calc
        2 * (2 * laurentX * Polynomial.aeval laurentX (Polynomial.Chebyshev.T ℂ ((d : ℤ) + 1)) -
            Polynomial.aeval laurentX (Polynomial.Chebyshev.T ℂ (d : ℤ)))
            = (2 * laurentX) * (2 * Polynomial.aeval laurentX (Polynomial.Chebyshev.T ℂ ((d : ℤ) + 1))) -
              (2 * Polynomial.aeval laurentX (Polynomial.Chebyshev.T ℂ (d : ℤ))) := by ring
        _ = (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) *
              (LaurentPolynomial.T ((d : ℤ) + 1) + LaurentPolynomial.T (-((d : ℤ) + 1))) -
              (LaurentPolynomial.T (d : ℤ) + LaurentPolynomial.T (-(d : ℤ))) := by
              rw [h2x, ih1, ih0]
        _ = LaurentPolynomial.T (1 + ((d : ℤ) + 1)) +
            LaurentPolynomial.T (1 + -((d : ℤ) + 1)) +
            LaurentPolynomial.T (-1 + ((d : ℤ) + 1)) +
            LaurentPolynomial.T (-1 + -((d : ℤ) + 1)) -
            (LaurentPolynomial.T (d : ℤ) + LaurentPolynomial.T (-(d : ℤ))) := by
              simp only [mul_add, add_mul, ← LaurentPolynomial.T_add]
              ring
        _ = LaurentPolynomial.T ((d : ℤ) + 2) + LaurentPolynomial.T (-((d : ℤ) + 2)) := by
              have e1 : (1 : ℤ) + ((d : ℤ) + 1) = (d : ℤ) + 2 := by omega
              have e2 : (1 : ℤ) + -((d : ℤ) + 1) = -(d : ℤ) := by omega
              have e3 : (-1 : ℤ) + ((d : ℤ) + 1) = (d : ℤ) := by omega
              have e4 : (-1 : ℤ) + -((d : ℤ) + 1) = -((d : ℤ) + 2) := by omega
              rw [e1, e2, e3, e4]
              ring

private lemma coeff_laurentX_pow_step (n : ℕ) (k : ℤ) :
    (laurentX ^ (n + 1)).coeff k =
      (1 / 2 : ℂ) * ((laurentX ^ n).coeff (k - 1) + (laurentX ^ n).coeff (k + 1)) := by
  rw [pow_succ]
  unfold laurentX
  rw [mul_left_comm, coeff_C_mul, mul_add, coeff_add_apply, coeff_mul_T, coeff_mul_T]
  have hsub : k - (-1 : ℤ) = k + 1 := by omega
  rw [hsub]

private lemma aeval_laurentX_as_sum (p : Polynomial ℂ) :
    Polynomial.aeval laurentX p =
      ∑ i ∈ Finset.range (p.natDegree + 1),
        LaurentPolynomial.C (p.coeff i) * laurentX ^ i := by
  conv_lhs => rw [p.as_sum_range]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.aeval_monomial, LaurentPolynomial.C_eq_algebraMap]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ[T;T⁻¹]) (k : ℤ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add_apply, ih]

private lemma aeval_laurentX_coeff_top (p : Polynomial ℂ) (_hp : p ≠ 0) :
    (Polynomial.aeval laurentX p).coeff (p.natDegree : ℤ) =
      p.leadingCoeff * (1 / 2 : ℂ) ^ p.natDegree ∧
    ∀ k : ℤ, (p.natDegree : ℤ) < k → (Polynomial.aeval laurentX p).coeff k = 0 := by
  have hpow : ∀ n : ℕ, (laurentX ^ n).coeff (n : ℤ) = (1 / 2 : ℂ) ^ n ∧
      ∀ k : ℤ, (n : ℤ) < k → (laurentX ^ n).coeff k = 0 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero]
      refine ⟨?_, ?_⟩
      · rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]; simp
      · intro k hk
        rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
        simp [show (0 : ℤ) ≠ k by omega]
    | succ n ih =>
      refine ⟨?_, ?_⟩
      · rw [coeff_laurentX_pow_step]
        have e1 : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
        have e2 : (n : ℤ) < ((n + 1 : ℕ) : ℤ) + 1 := by omega
        rw [e1, ih.1, ih.2 _ e2, add_zero, pow_succ']
      · intro k hk
        rw [coeff_laurentX_pow_step, ih.2 (k - 1) (by omega), ih.2 (k + 1) (by omega),
            add_zero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [aeval_laurentX_as_sum, coeff_finset_sum]
    rw [Finset.sum_eq_single p.natDegree]
    · rw [coeff_C_mul, (hpow p.natDegree).1, Polynomial.leadingCoeff]
    · intro i hi hne
      have hlt : i < p.natDegree := by
        have := Finset.mem_range.mp hi
        omega
      rw [coeff_C_mul, (hpow i).2 (p.natDegree : ℤ) (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  · intro k hk
    rw [aeval_laurentX_as_sum, coeff_finset_sum, Finset.sum_eq_zero]
    intro i hi
    have hle : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_C_mul, (hpow i).2 k (by omega), mul_zero]

private lemma aeval_laurentX_injective :
    Function.Injective (Polynomial.aeval (R := ℂ) laurentX) := by
  intro p₁ p₂ h
  by_contra hne
  have hdiff : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hzero : Polynomial.aeval laurentX (p₁ - p₂) = 0 := by
    rw [map_sub, h, sub_self]
  have htop := (aeval_laurentX_coeff_top (p₁ - p₂) hdiff).1
  rw [hzero] at htop
  have h0 : (0 : ℂ[T;T⁻¹]).coeff ((p₁ - p₂).natDegree : ℤ) = 0 := by simp
  rw [h0] at htop
  have hlc : (p₁ - p₂).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hdiff
  have hhalf : (1 / 2 : ℂ) ^ (p₁ - p₂).natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hlc hhalf htop.symm

private lemma aeval_laurentX_symm (p : Polynomial ℂ) (k : ℤ) :
    (Polynomial.aeval laurentX p).coeff (-k) = (Polynomial.aeval laurentX p).coeff k := by
  have hpow : ∀ n : ℕ, ∀ j : ℤ, (laurentX ^ n).coeff (-j) = (laurentX ^ n).coeff j := by
    intro n
    induction n with
    | zero =>
      intro j
      simp only [pow_zero, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
      by_cases hj : j = 0
      · subst hj; simp
      · have h1 : (0 : ℤ) ≠ -j := by omega
        have h2 : (0 : ℤ) ≠ j := by omega
        simp [h1, h2]
    | succ n ih =>
      intro j
      rw [coeff_laurentX_pow_step, coeff_laurentX_pow_step]
      have e1 : -j - 1 = -(j + 1) := by omega
      have e2 : -j + 1 = -(j - 1) := by omega
      rw [e1, e2, ih (j + 1), ih (j - 1), add_comm]
  rw [aeval_laurentX_as_sum, coeff_finset_sum, coeff_finset_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_C_mul, coeff_C_mul, hpow i k]

private lemma chebyshev_classification_complex (d : ℕ) (f g : Polynomial ℂ)
    (hd : 1 ≤ d) (hdeg : f.natDegree = d)
    (hpell : f ^ 2 - 1 = (Polynomial.X ^ 2 - 1) * g ^ 2) :
    f = Polynomial.Chebyshev.T ℂ d ∨ f = -Polynomial.Chebyshev.T ℂ d := by
  set F : ℂ[T;T⁻¹] := Polynomial.aeval laurentX f
  set G : ℂ[T;T⁻¹] := Polynomial.aeval laurentX g
  set w : ℂ[T;T⁻¹] := F + laurentY * G
  set w' : ℂ[T;T⁻¹] := F - laurentY * G
  have hww' : w * w' = 1 := by
    have hmap := congrArg (Polynomial.aeval laurentX) hpell
    simp only [map_sub, map_pow, map_one, map_mul, Polynomial.aeval_X] at hmap
    calc
      w * w' = F ^ 2 - laurentY ^ 2 * G ^ 2 := by ring
      _ = F ^ 2 - (laurentX ^ 2 - 1) * G ^ 2 := by rw [laurentX_sq_sub_one]
      _ = 1 := by
          have : F ^ 2 - 1 = (laurentX ^ 2 - 1) * G ^ 2 := hmap
          linear_combination this
  obtain ⟨c, m, hc_ne, hw_eq, hw'_eq⟩ := laurent_unit_monomial w w' hww'
  have h2F : (2 : ℂ[T;T⁻¹]) * F =
      LaurentPolynomial.C c * LaurentPolynomial.T m +
      LaurentPolynomial.C c⁻¹ * LaurentPolynomial.T (-m) := by
    have hadd : w + w' = (2 : ℂ[T;T⁻¹]) * F := by ring
    rw [← hadd, hw_eq, hw'_eq]
  have h2F_apply : ∀ k : ℤ, (2 : ℂ) * F.coeff k =
      (if k = m then c else 0) + (if k = -m then c⁻¹ else 0) := by
    intro k
    have h1 := congrArg (fun q : ℂ[T;T⁻¹] => q.coeff k) h2F
    rw [coeff_add_apply, coeff_C_mul_T, coeff_C_mul_T] at h1
    have h2l : ((2 : ℂ[T;T⁻¹]) * F).coeff k = (2 : ℂ) * F.coeff k := by
      rw [laurentC_ofNat 2, coeff_C_mul]
    rw [h2l] at h1
    exact h1
  have hf_ne : f ≠ 0 := by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have hFd_ne : F.coeff (d : ℤ) ≠ 0 := by
    have htop := (aeval_laurentX_coeff_top f hf_ne).1
    rw [hdeg] at htop
    rw [htop]
    exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf_ne) (pow_ne_zero _ (by norm_num))
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have hval := h2F_apply (d : ℤ)
    rw [hm0] at hval
    have hd_ne : (d : ℤ) ≠ 0 := by omega
    have hne' : (d : ℤ) ≠ -(0 : ℤ) := by omega
    simp only [hd_ne, hne', ↓reduceIte, add_zero] at hval
    have : F.coeff (d : ℤ) = 0 := (mul_eq_zero.mp hval).resolve_left (by norm_num)
    exact hFd_ne this
  have hsymm : c = c⁻¹ := by
    have h1 := h2F_apply m
    have h2 := h2F_apply (-m)
    rw [aeval_laurentX_symm f m] at h2
    have hm_ne_neg : m ≠ -m := by omega
    have hneg_ne : -m ≠ m := by omega
    simp only [↓reduceIte, hm_ne_neg, hneg_ne, add_zero, zero_add] at h1 h2
    exact h1.symm.trans h2
  have hc_pm : c = 1 ∨ c = -1 := by
    have hsq : c ^ 2 = 1 := by
      calc c ^ 2 = c * c := sq c
      _ = c * c⁻¹ := by rw [← hsymm]
      _ = 1 := mul_inv_cancel₀ hc_ne
    exact sq_eq_one_iff.mp hsq
  have hm_abs : m = (d : ℤ) ∨ m = -(d : ℤ) := by
    have hval := h2F_apply (d : ℤ)
    by_contra hneither
    push Not at hneither
    have h1 : (d : ℤ) ≠ m := Ne.symm hneither.1
    have h2 : (d : ℤ) ≠ -m := by omega
    simp only [h1, h2, ↓reduceIte, add_zero] at hval
    have : F.coeff (d : ℤ) = 0 := (mul_eq_zero.mp hval).resolve_left (by norm_num)
    exact hFd_ne this
  have hT_eq : LaurentPolynomial.T m + LaurentPolynomial.T (-m) =
      (LaurentPolynomial.T (d : ℤ) : ℂ[T;T⁻¹]) + LaurentPolynomial.T (-(d : ℤ)) := by
    rcases hm_abs with rfl | rfl
    · rfl
    · rw [neg_neg, add_comm]
  have h2F_cheb : (2 : ℂ[T;T⁻¹]) * F =
      LaurentPolynomial.C c *
        ((2 : ℂ[T;T⁻¹]) * Polynomial.aeval laurentX (Polynomial.Chebyshev.T ℂ d)) := by
    rw [aeval_laurentX_chebyshev d, ← hT_eq, h2F, ← hsymm, mul_add]
  have h2_cancel : ∀ p q : ℂ[T;T⁻¹], (2 : ℂ[T;T⁻¹]) * p = (2 : ℂ[T;T⁻¹]) * q → p = q := by
    intro p q hEq
    apply LaurentPolynomial.ext
    intro k
    have h1 := congrArg (fun r : ℂ[T;T⁻¹] => r.coeff k) hEq
    have h2p : ((2 : ℂ[T;T⁻¹]) * p).coeff k = (2 : ℂ) * p.coeff k := by
      rw [laurentC_ofNat 2, coeff_C_mul]
    have h2q : ((2 : ℂ[T;T⁻¹]) * q).coeff k = (2 : ℂ) * q.coeff k := by
      rw [laurentC_ofNat 2, coeff_C_mul]
    rw [h2p, h2q] at h1
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h1
  rcases hc_pm with rfl | rfl
  · left
    apply aeval_laurentX_injective
    apply h2_cancel
    simpa using h2F_cheb
  · right
    apply aeval_laurentX_injective
    apply h2_cancel
    simp only [map_neg, mul_neg]
    simpa [mul_neg] using h2F_cheb

/-- Complete unconditional proof of Section 6 (monomial and signed Chebyshev classification). -/
theorem proof_sec_6_special_classification_monomial_and_signed_chebyshev :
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
      f = Polynomial.Chebyshev.T ℂ d ∨ f = -Polynomial.Chebyshev.T ℂ d) := by
  refine ⟨?_, ?_, square_factorization_complex, chebyshev_classification_complex⟩
  · intro d χ hd heq
    have hd1 : ((d : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      linarith
    have hmul : ((d : ℚ) - 1) * χ = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hd1
  · intro d c hd hc
    constructor
    · obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (by omega : 0 < d - 1)
      have hl0 : l ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega : d - 1 ≠ 0)] at hl
        exact inv_ne_zero hc hl.symm
      refine ⟨l, hl0, fun z => ?_⟩
      have hpow : l ^ d = l * l ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      calc
        l⁻¹ * (c * (l * z) ^ d)
            = l⁻¹ * (c * (l ^ d * z ^ d)) := by rw [mul_pow]
        _ = (l⁻¹ * l) * (c * l ^ (d - 1)) * z ^ d := by rw [hpow]; ring
        _ = 1 * (c * c⁻¹) * z ^ d := by rw [inv_mul_cancel₀ hl0, hl]
        _ = z ^ d := by rw [mul_inv_cancel₀ hc, one_mul, one_mul]
    · obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq c (by omega : 0 < d + 1)
      have hl0 : l ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega : d + 1 ≠ 0)] at hl
        exact hc hl.symm
      refine ⟨l, hl0, fun z _ => ?_⟩
      have hpow : l ^ (d + 1) = l * l ^ d := pow_succ' l d
      calc
        l⁻¹ * (c * (l * z)⁻¹ ^ d)
            = l⁻¹ * (l ^ (d + 1) * (l⁻¹ ^ d * z⁻¹ ^ d)) := by
                rw [hl, mul_inv, mul_pow]
        _ = (l⁻¹ * l) * (l ^ d * l⁻¹ ^ d) * z⁻¹ ^ d := by rw [hpow]; ring
        _ = 1 * (l * l⁻¹) ^ d * z⁻¹ ^ d := by rw [inv_mul_cancel₀ hl0, ← mul_pow]
        _ = z⁻¹ ^ d := by rw [mul_inv_cancel₀ hl0, one_pow, one_mul, one_mul]

end CurveDML
