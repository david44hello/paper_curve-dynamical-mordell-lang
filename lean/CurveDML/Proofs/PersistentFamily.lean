-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 Proofs: Lemma 2.1 and Equation (5)

Proves the unconditional pure-Mathlib core engine
`CurveDML.proof_lem_2_1_persistent_family_and_reciprocal_cycle_bound`:
1. Genus-to-degree ratio decay under downward projections;
2. König diagonal extraction of a persistent compatible sequence in a projective system of
   finite sets;
3. Pointwise simultaneous-cycle reciprocal inequality and the uniform `4 / d^n` expected
   discrepancy bound (Equation (5)).
-/

public section

open scoped BigOperators

namespace CurveDML

private lemma projStep_one_step (P : ProjectiveSystem) :
    ∀ (k j n : ℕ) (hn1 : (j + 1) + k = n) (hn0 : j + (k + 1) = n) (y : P.F n),
      P.proj j (P.projStep (j + 1) k (hn1.symm ▸ y)) =
        P.projStep j (k + 1) (hn0.symm ▸ y) := by
  intro k
  induction k with
  | zero =>
    intro j n hn1 hn0 y
    subst hn0
    have heq : hn1 = rfl := Subsingleton.elim _ _
    subst heq
    rfl
  | succ k ih =>
    intro j n hn1 hn0 y
    subst hn0
    have h1 : (j + 1) + k = j + (k + 1) := by omega
    have h2 : j + (k + 1) = j + (k + 1) := rfl
    have hstep := ih j (j + (k + 1)) h1 h2 (P.proj (j + (k + 1)) y)
    have hlhs :
        P.projStep (j + 1) (k + 1) (hn1.symm ▸ y) =
          P.projStep (j + 1) k (h1.symm ▸ P.proj (j + (k + 1)) y) := by
      have hcast : ∀ (m : ℕ) (hm : (j + 1) + k = m) (hm' : (j + 1) + (k + 1) = m + 1)
          (z : P.F (m + 1)),
          P.projStep (j + 1) (k + 1) (hm'.symm ▸ z) =
            P.projStep (j + 1) k (hm.symm ▸ P.proj m z) := by
        intro m hm hm' z
        subst hm
        have : hm' = rfl := Subsingleton.elim _ _
        subst this
        rfl
      exact hcast (j + (k + 1)) h1 hn1 y
    rw [hlhs, hstep]
    rfl

private lemma infinite_pigeonhole_nat {α : Type*} [Finite α]
    (f : ℕ → α) (I : Set ℕ) (hI : I.Infinite) :
    ∃ a : α, (I ∩ {m | f m = a}).Infinite := by
  by_contra hall
  push Not at hall
  have hfin : (⋃ a : α, I ∩ {m | f m = a}).Finite := Set.finite_iUnion hall
  have hsub : I ⊆ ⋃ a : α, I ∩ {m | f m = a} := by
    intro m hm
    exact Set.mem_iUnion.mpr ⟨f m, hm, rfl⟩
  exact hI (hfin.subset hsub)

private lemma lem_2_1_ratio_decay :
    ∀ (d j n s a a' g g' : ℕ) (R : ℝ),
      2 ≤ d → j ≤ n → 1 ≤ s → 1 ≤ a → 1 ≤ a' → a' ≤ d ^ j →
      s * a' = d ^ (n - j) * a →
      (s : ℤ) * (2 * (g' : ℤ) - 2) ≤ 2 * (g : ℤ) - 2 →
      0 < R → (2 * (g : ℤ) - 2 : ℝ) ≤ R * (a : ℝ) →
      ((2 * (g' : ℤ) - 2 : ℝ) ≤ R * (a' : ℝ) / ((d : ℝ) ^ (n - j))) ∧
      (R * ((d : ℝ) ^ (2 * j)) < 2 * ((d : ℝ) ^ n) → g' ≤ 1) := by
  intro d j n s a a' g g' R hd hjn hs _ _ ha'le hdeg hgen hR hbd
  have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
  have hspos : (0 : ℝ) < (s : ℝ) := by positivity
  have hdnjpos : (0 : ℝ) < (d : ℝ) ^ (n - j) := pow_pos hdpos _
  have hdegR : (s : ℝ) * (a' : ℝ) = (d : ℝ) ^ (n - j) * (a : ℝ) := by exact_mod_cast hdeg
  have hgenR : (s : ℝ) * (2 * (g' : ℝ) - 2) ≤ 2 * (g : ℝ) - 2 := by exact_mod_cast hgen
  have hstep1 : (s : ℝ) * (2 * (g' : ℝ) - 2) ≤ R * (a : ℝ) := hgenR.trans (by
    simpa using hbd)
  have hmain : (2 * (g' : ℝ) - 2) ≤ R * (a' : ℝ) / ((d : ℝ) ^ (n - j)) := by
    rw [le_div_iff₀ hdnjpos]
    have hmul : (s : ℝ) * ((2 * (g' : ℝ) - 2) * (d : ℝ) ^ (n - j)) ≤
        (s : ℝ) * (R * (a' : ℝ)) := by
      calc
        (s : ℝ) * ((2 * (g' : ℝ) - 2) * (d : ℝ) ^ (n - j))
            = ((s : ℝ) * (2 * (g' : ℝ) - 2)) * (d : ℝ) ^ (n - j) := by ring
        _ ≤ (R * (a : ℝ)) * (d : ℝ) ^ (n - j) :=
            mul_le_mul_of_nonneg_right hstep1 hdnjpos.le
        _ = R * ((d : ℝ) ^ (n - j) * (a : ℝ)) := by ring
        _ = R * ((s : ℝ) * (a' : ℝ)) := by rw [← hdegR]
        _ = (s : ℝ) * (R * (a' : ℝ)) := by ring
    exact le_of_mul_le_mul_left hmul hspos
  refine ⟨by simpa using hmain, ?_⟩
  intro hlt
  have hdnpos : (0 : ℝ) < (d : ℝ) ^ n := pow_pos hdpos n
  have hdjpos : (0 : ℝ) < (d : ℝ) ^ j := pow_pos hdpos j
  have ha'R : (a' : ℝ) ≤ (d : ℝ) ^ j := by exact_mod_cast ha'le
  have hpow : (d : ℝ) ^ (n - j) * (d : ℝ) ^ j = (d : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  have hpow2 : (d : ℝ) ^ j * (d : ℝ) ^ j = (d : ℝ) ^ (2 * j) := by
    rw [← pow_add, two_mul]
  have h1 : (2 * (g' : ℝ) - 2) * (d : ℝ) ^ n ≤ R * (d : ℝ) ^ (2 * j) := by
    have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hdnjpos).mp hmain) hdjpos.le
    calc
      (2 * (g' : ℝ) - 2) * (d : ℝ) ^ n
          = (2 * (g' : ℝ) - 2) * (d : ℝ) ^ (n - j) * (d : ℝ) ^ j := by
              rw [mul_assoc, hpow]
      _ ≤ (R * (a' : ℝ)) * (d : ℝ) ^ j := hmul
      _ ≤ (R * (d : ℝ) ^ j) * (d : ℝ) ^ j := by
            have := mul_le_mul_of_nonneg_left ha'R hR.le
            exact mul_le_mul_of_nonneg_right this hdjpos.le
      _ = R * (d : ℝ) ^ (2 * j) := by rw [mul_assoc, hpow2]
  have h2 : (2 * (g' : ℝ) - 2) * (d : ℝ) ^ n < 2 * (d : ℝ) ^ n := lt_of_le_of_lt h1 hlt
  have h3 : 2 * (g' : ℝ) - 2 < 2 := lt_of_mul_lt_mul_right h2 hdnpos.le
  have h4 : (g' : ℝ) < 2 := by linarith
  have h5 : g' < 2 := by exact_mod_cast h4
  omega

private lemma lem_2_1_konig_extraction :
    ∀ (P : ProjectiveSystem) (S : ∀ j, Set (P.F j))
      (depth : ℕ → ℕ) (x : ∀ m, P.F (depth m)),
      (∀ B : ℕ, ∃ m₀, ∀ m ≥ m₀, B ≤ depth m) →
      (∀ j : ℕ, ∃ m₀, ∀ m ≥ m₀, ∀ k : ℕ, ∀ hk : j + k = depth m,
        P.projStep j k (hk.symm ▸ x m) ∈ S j) →
      ∃ seq : ∀ j : ℕ, P.F j,
        (∀ j, P.proj j (seq (j + 1)) = seq j) ∧ (∀ j, seq j ∈ S j) := by
  intro P S depth x hdepth hS
  let projAt : ∀ (j m : ℕ), j ≤ depth m → P.F j :=
    fun j m h => P.projStep j (depth m - j) ((Nat.add_sub_of_le h).symm ▸ x m)
  let InfHit : ∀ j : ℕ, P.F j → Prop :=
    fun j c => {m : ℕ | ∃ h : j ≤ depth m, projAt j m h = c}.Infinite
  have hbase : ∃ c : P.F 0, InfHit 0 c := by
    obtain ⟨c, hc⟩ := infinite_pigeonhole_nat
      (fun m => projAt 0 m (Nat.zero_le _)) Set.univ Set.infinite_univ
    refine ⟨c, hc.mono ?_⟩
    intro m hm
    exact ⟨Nat.zero_le _, hm.2⟩
  have hstep : ∀ (j : ℕ) (c : P.F j), InfHit j c →
      ∃ c' : P.F (j + 1), P.proj j c' = c ∧ InfHit (j + 1) c' := by
    intro j c hc
    obtain ⟨m₁, hm₁⟩ := hdepth (j + 1)
    let I : Set ℕ := {m : ℕ | m₁ ≤ m ∧ ∃ h : j ≤ depth m, projAt j m h = c}
    have hIinf : I.Infinite := by
      have hdiff : ({m : ℕ | ∃ h : j ≤ depth m, projAt j m h = c} \
          {m : ℕ | m < m₁}).Infinite :=
        hc.sdiff (Set.finite_lt_nat m₁)
      exact hdiff.mono (fun m hm => ⟨Nat.le_of_not_lt hm.2, hm.1⟩)
    let g : ℕ → Option (P.F (j + 1)) :=
      fun m => if h : j + 1 ≤ depth m then some (projAt (j + 1) m h) else none
    obtain ⟨opt, hopt⟩ := infinite_pigeonhole_nat g I hIinf
    obtain ⟨m_wit, hm_wit⟩ := hopt.nonempty
    have hle_wit : j + 1 ≤ depth m_wit := hm₁ m_wit hm_wit.1.1
    have hopt_eq : opt = some (projAt (j + 1) m_wit hle_wit) := by
      have hgm : g m_wit = opt := hm_wit.2
      dsimp only [g] at hgm
      rw [dite_eq_left hle_wit] at hgm
      exact hgm.symm
    let c' : P.F (j + 1) := projAt (j + 1) m_wit hle_wit
    refine ⟨c', ?_, ?_⟩
    · have hcompat := projStep_one_step P (depth m_wit - (j + 1)) j (depth m_wit)
        (Nat.add_sub_of_le hle_wit)
        (by omega)
        (x m_wit)
      obtain ⟨hle0, hproj0⟩ := hm_wit.1.2
      have hsub_eq : depth m_wit - j = (depth m_wit - (j + 1)) + 1 := by omega
      have hproj0' : P.projStep j ((depth m_wit - (j + 1)) + 1)
          ((show j + ((depth m_wit - (j + 1)) + 1) = depth m_wit by omega).symm ▸ x m_wit) = c := by
        have haux : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : j + k₁ = depth m_wit)
            (h2 : j + k₂ = depth m_wit),
            P.projStep j k₁ (h1.symm ▸ x m_wit) = P.projStep j k₂ (h2.symm ▸ x m_wit) := by
          intro k₁ k₂ hk h1 h2
          subst hk
          rfl
        rw [← haux (depth m_wit - j) ((depth m_wit - (j + 1)) + 1) hsub_eq
            (Nat.add_sub_of_le hle0) (by omega)]
        exact hproj0
      exact hcompat.trans hproj0'
    · refine hopt.mono ?_
      intro m ⟨hmI, hgm⟩
      have hle : j + 1 ≤ depth m := hm₁ m hmI.1
      refine ⟨hle, ?_⟩
      change g m = opt at hgm
      dsimp only [g] at hgm
      rw [dite_eq_left hle, hopt_eq] at hgm
      exact Option.some.inj hgm
  let build : (j : ℕ) → {c : P.F j // InfHit j c} :=
    Nat.rec
      ⟨Classical.choose hbase, Classical.choose_spec hbase⟩
      (fun j prev =>
        ⟨Classical.choose (hstep j prev.1 prev.2),
         (Classical.choose_spec (hstep j prev.1 prev.2)).2⟩)
  refine ⟨fun j => (build j).1, ?_, ?_⟩
  · intro j
    exact (Classical.choose_spec (hstep j (build j).1 (build j).2)).1
  · intro j
    obtain ⟨m₀, hm₀⟩ := hS j
    have hinf := (build j).2
    have hdiff : ({m : ℕ | ∃ h : j ≤ depth m, projAt j m h = (build j).1} \
        {m : ℕ | m < m₀}).Infinite := hinf.sdiff (Set.finite_lt_nat m₀)
    obtain ⟨m, ⟨⟨hjm, hpm⟩, hge⟩⟩ := hdiff.nonempty
    change (build j).1 ∈ S j
    rw [← hpm]
    exact hm₀ m (Nat.le_of_not_lt hge) (depth m - j) (Nat.add_sub_of_le hjm)

private lemma eq5_pointwise (l₁ l₂ : ℕ) (h1 : 1 ≤ l₁) (h2 : 1 ≤ l₂) :
    |(1 : ℝ) / (l₁ : ℝ) - (1 : ℝ) / (l₂ : ℝ)| ≤
      (1 : ℝ) / (l₁ : ℝ) + (1 : ℝ) / (l₂ : ℝ) - (2 : ℝ) / (Nat.lcm l₁ l₂ : ℝ) := by
  have hl1 : (0 : ℝ) < (l₁ : ℝ) := by positivity
  have hl2 : (0 : ℝ) < (l₂ : ℝ) := by positivity
  have hlcm_pos : 0 < Nat.lcm l₁ l₂ := Nat.lcm_pos (by omega) (by omega)
  have h1_le : (l₁ : ℝ) ≤ (Nat.lcm l₁ l₂ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_left l₁ l₂)
  have h2_le : (l₂ : ℝ) ≤ (Nat.lcm l₁ l₂ : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right l₁ l₂)
  have hinv1 : (1 : ℝ) / (Nat.lcm l₁ l₂ : ℝ) ≤ (1 : ℝ) / (l₁ : ℝ) :=
    one_div_le_one_div_of_le hl1 h1_le
  have hinv2 : (1 : ℝ) / (Nat.lcm l₁ l₂ : ℝ) ≤ (1 : ℝ) / (l₂ : ℝ) :=
    one_div_le_one_div_of_le hl2 h2_le
  have h2lcm : (2 : ℝ) / (Nat.lcm l₁ l₂ : ℝ) =
      (1 : ℝ) / (Nat.lcm l₁ l₂ : ℝ) + (1 : ℝ) / (Nat.lcm l₁ l₂ : ℝ) := by ring
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- Complete unconditional proof of Section 2 (Lemma 2.1 and Equation (5)). -/
theorem proof_lem_2_1_persistent_family_and_reciprocal_cycle_bound :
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
        4 / ((d : ℝ) ^ n)) := by
  refine ⟨lem_2_1_ratio_decay, lem_2_1_konig_extraction, eq5_pointwise, ?_⟩
  intro Ω _ d n a l₁ l₂ hd ha hcard hl1 hl2 hR1 hR2
  have hsum : (∑ p : Ω, |(1 : ℝ) / (l₁ p : ℝ) - (1 : ℝ) / (l₂ p : ℝ)|) ≤ 4 * (a : ℝ) := by
    calc
      (∑ p : Ω, |(1 : ℝ) / (l₁ p : ℝ) - (1 : ℝ) / (l₂ p : ℝ)|)
          ≤ ∑ p : Ω, ((1 : ℝ) / (l₁ p : ℝ) + (1 : ℝ) / (l₂ p : ℝ) -
              (2 : ℝ) / (Nat.lcm (l₁ p) (l₂ p) : ℝ)) :=
            Finset.sum_le_sum (fun p _ => eq5_pointwise (l₁ p) (l₂ p) (hl1 p) (hl2 p))
      _ = (∑ p : Ω, ((1 : ℝ) / (l₁ p : ℝ) - (1 : ℝ) / (Nat.lcm (l₁ p) (l₂ p) : ℝ))) +
          (∑ p : Ω, ((1 : ℝ) / (l₂ p : ℝ) - (1 : ℝ) / (Nat.lcm (l₁ p) (l₂ p) : ℝ))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun p _ => ?_)
            ring
      _ ≤ 2 * (a : ℝ) + 2 * (a : ℝ) := add_le_add hR1 hR2
      _ = 4 * (a : ℝ) := by ring
  have hdnpos : (0 : ℝ) < (d : ℝ) ^ n := by positivity
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  have hcardR : (Fintype.card Ω : ℝ) = (d : ℝ) ^ n * (a : ℝ) := by exact_mod_cast hcard
  rw [hcardR, div_le_div_iff₀ (mul_pos hdnpos hapos) hdnpos]
  calc
    (∑ p : Ω, |(1 : ℝ) / (l₁ p : ℝ) - (1 : ℝ) / (l₂ p : ℝ)|) * (d : ℝ) ^ n
        ≤ (4 * (a : ℝ)) * (d : ℝ) ^ n := mul_le_mul_of_nonneg_right hsum hdnpos.le
    _ = 4 * ((d : ℝ) ^ n * (a : ℝ)) := by ring

end CurveDML
