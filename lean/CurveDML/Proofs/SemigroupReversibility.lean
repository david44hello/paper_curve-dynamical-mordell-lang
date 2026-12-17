-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Invariant means, reversibility and positive iterates -/

namespace CurveDML

private theorem prob_upper {α : Type*} (m : FinitelyAdditiveProb α) (E : Set α) :
    m.μ E ≤ 1 := by
  have h := m.add_disjoint E Eᶜ (Set.disjoint_left.mpr fun _ hx hc => hc hx)
  rw [Set.union_compl_self, m.univ_eq_one] at h
  linarith [m.nonneg Eᶜ]

/-- Every principal right ideal has full mass. -/
private theorem right_ideal_full {X : Type*} (S : MapSemigroup X)
    (m : FinitelyAdditiveProb S.carrier) (hm : IsLeftInvariantMean S m)
    (A : S.carrier) :
    m.μ {f : S.carrier | ∃ g ∈ S.carrier, A.val ∘ g = f.val} = 1 := by
  rw [← hm A]
  refine Eq.trans (congrArg m.μ (Set.eq_univ_of_forall ?_)) m.univ_eq_one
  intro B
  exact ⟨B.val, B.property, rfl⟩

private theorem intersect_ideals {X : Type*} (S : MapSemigroup X)
    (m : FinitelyAdditiveProb S.carrier) (hm : IsLeftInvariantMean S m) :
    IsLeftReversible S := by
  intro A ha B hb
  let E := {f : S.carrier | ∃ g ∈ S.carrier, A ∘ g = f.val}
  let F := {f : S.carrier | ∃ g ∈ S.carrier, B ∘ g = f.val}
  have he : m.μ E = 1 := right_ideal_full S m hm ⟨A, ha⟩
  have hf : m.μ F = 1 := right_ideal_full S m hm ⟨B, hb⟩
  by_contra h
  have hd : Disjoint E F := by
    apply Set.disjoint_left.mpr
    rintro f ⟨g,hg,hg'⟩ ⟨k,hk,hk'⟩
    exact h ⟨g,hg,k,hk,hg'.trans hk'.symm⟩
  linarith [m.add_disjoint E F hd, prob_upper m (E ∪ F)]

/-- Positive iterates remain in the semigroup, even without an identity. -/
public theorem MapSemigroup.iterate_mem {X : Type*} (S : MapSemigroup X)
    {f : X → X} (hf : f ∈ S.carrier) {k : ℕ} (hk : 0 < k) : f^[k] ∈ S.carrier := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hf
    | succ k =>
      rw [Function.iterate_succ']
      exact S.comp_mem hf (ih (by omega))

private theorem common_reversible {X : Type*} (S : MapSemigroup X)
    (hc : ∀ A ∈ S.carrier, ∀ B ∈ S.carrier, HasCommonIterate A B) :
    IsLeftReversible S := by
  intro A ha B hb
  obtain ⟨k,l,hk,hl,he⟩ := hc A ha B hb
  refine ⟨A^[k+k-1], S.iterate_mem ha (by omega), B^[l+l-1],
    S.iterate_mem hb (by omega), ?_⟩
  rw [← Function.iterate_succ', ← Function.iterate_succ',
    show (k+k-1).succ = k+k by omega, show (l+l-1).succ = l+l by omega,
    Function.iterate_add, Function.iterate_add, he]

private theorem monomial_iterate (d n : ℕ) (z : ℂ) :
    (fun x : ℂ => x ^ d)^[n] z = z ^ (d ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]

/-- The semigroup deductions and the power-map obstruction in the special case. -/
public theorem proof_sec_10_semigroup_reversibility_and_special_counterexample :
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
          (fun z : ℂ => z ^ 3)^[m] (t ^ (2 ^ n)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X S
    refine ⟨fun ⟨m, hm⟩ => ⟨m, hm.1⟩, fun ⟨m, hm⟩ => intersect_ideals S m hm,
      common_reversible S, ?_⟩
    intro P hp hc A ha
    obtain ⟨k,l,hk,_,he⟩ := hc P hp A ha
    exact ⟨k,hk,by rw [he, ← Function.iterate_succ', ← Function.iterate_succ]⟩
  · rintro X P A B ⟨i,j,hi,hj,hA⟩ ⟨k,l,hk,hl,hB⟩
    refine ⟨j*k,l*i,Nat.mul_pos hj hk,Nat.mul_pos hl hi,?_⟩
    rw [Function.iterate_mul, Function.iterate_mul, ← hA, ← hB,
      ← Function.iterate_mul, ← Function.iterate_mul, Nat.mul_comm i k]
  · intro k l hk _ he
    have h := congrFun he 2
    rw [monomial_iterate, monomial_iterate] at h
    have heq : (2 : ℕ) ^ (2 ^ k) = 2 ^ (3 ^ l) := by exact_mod_cast h
    have hh : (2 : ℕ) ^ k = 3 ^ l := Nat.pow_right_injective (by decide : 2 ≤ 2) heq
    have hdiv := dvd_pow_self (2 : ℕ) hk.ne'
    rw [hh] at hdiv
    exact (by decide : ¬ 2 ∣ (3 : ℕ)) (Nat.prime_two.dvd_of_dvd_pow hdiv)
  · intro n m _ _ t
    rw [monomial_iterate, monomial_iterate, ← pow_mul, ← pow_mul, Nat.mul_comm]

end CurveDML
