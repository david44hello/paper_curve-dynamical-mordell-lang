-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Card

/-! # The fibre-square count and the uniform projection bound -/

namespace FibreSquare

open Finset

/-- Ordered pairs with equal image account for at least a fraction
`1 / q` of all pairs when there are at most `q` image classes. -/
public theorem equal_image_pairs {X Y : Type*} [DecidableEq Y] (s : Finset X) (t : Finset Y)
    (f : X → Y) (hf : ∀ x ∈ s, f x ∈ t) :
    s.card ^ 2 ≤ t.card * ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card := by
  let pairs := (s ×ˢ s).filter (fun p => f p.1 = f p.2)
  let fibre (y : Y) := s.filter (fun x => f x = y)
  have cnt : s.card = ∑ y ∈ t, (fibre y).card := card_eq_sum_card_fiberwise hf
  have pair_map : ∀ p ∈ pairs, f p.1 ∈ t := by
    intro p hp
    exact hf p.1 (mem_product.mp (mem_filter.mp hp).1).1
  have cnt' : pairs.card = ∑ y ∈ t, (fibre y).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (s := pairs) (f := fun p : X × X => f p.1) (t := t) pair_map]
    refine sum_congr rfl ?_
    intro y _
    have eq : pairs.filter (fun p => f p.1 = y) = fibre y ×ˢ fibre y := by
      ext ⟨x,z⟩
      simp only [pairs, fibre, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hx,hz⟩,h⟩,hy⟩
        exact ⟨⟨hx,hy⟩,hz,h.symm.trans hy⟩
      · rintro ⟨⟨hx,hy⟩,hz,hy'⟩
        exact ⟨⟨⟨hx,hz⟩,hy.trans hy'.symm⟩,hy⟩
    rw [eq, card_product, sq]
  change s.card ^ 2 ≤ t.card * pairs.card
  rw [cnt, cnt']
  simpa using sum_mul_sq_le_sq_mul_sq t (fun _ => 1) (fun y => (fibre y).card)

/-- The local ramification cost on the normalized square. -/
public theorem gcd_cost {i j : ℕ} (hi : 0 < i) :
    j - i.gcd j ≤ i * (j - 1) := by
  have hg := Nat.gcd_pos_of_pos_left j hi
  exact (Nat.sub_le_sub_left hg j).trans (Nat.le_mul_of_pos_left _ hi)

/-- Dividing the retained components into old and new ones controls the
second projection degree. The costs are allowed to vanish. -/
public theorem absorb {a b q L M C old fresh : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hM : 2 * q * C < M) (hretain : a * b ≤ q * (old + fresh))
    (hold : old ≤ a * L) (hcost : M * fresh ≤ C * (a * b)) :
    b ≤ 2 * q * L := by
  have hMpos : 0 < M := lt_of_le_of_lt (mul_nonneg (mul_nonneg (by norm_num) hq) hC) hM
  have half : M * (q * fresh) ≤ M * (a * b) / 2 := by
    linarith only [mul_le_mul_of_nonneg_left hcost hq,
      mul_le_mul_of_nonneg_right hM.le (mul_nonneg ha.le hb)]
  have hnew : q * fresh ≤ a * b / 2 :=
    le_of_mul_le_mul_left (by rw [← mul_div_assoc]; exact half) hMpos
  apply le_of_mul_le_mul_left _ ha
  linarith only [hretain, hnew, mul_le_mul_of_nonneg_left hold hq]

end FibreSquare

namespace CurveDML

/-- Projection-degree bounds from the two tower relations and the retained
degree estimate. Only the actual positive projection sums require division. -/
public theorem proof_sec_7_fibre_square_degree_sum_bound :
    (∀ (q : ℕ) (s : Fin q → ℝ), 1 ≤ q →
      (∑ j : Fin q, s j) ^ 2 ≤ (q : ℝ) * ∑ j : Fin q, (s j) ^ 2) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → j - Nat.gcd i j ≤ i * (j - 1)) ∧
    (∀ (d k p q D E a b l : ℕ) (c C₀ M : ℝ),
      2 ≤ d → 1 ≤ p → 1 ≤ q → 1 ≤ D → 1 ≤ E → 1 ≤ a → 1 ≤ b →
      1 ≤ c → 0 ≤ C₀ → 2 * (q : ℝ) * C₀ < M →
      (D : ℝ) ≤ c * (E : ℝ) → (E : ℝ) ≤ c * (D : ℝ) →
      D * a = p * l → E * b = q * l →
      M * ((a : ℝ) * (b : ℝ) / (q : ℝ) - (a : ℝ) * ((d : ℝ) ^ k)) ≤
        C₀ * (a : ℝ) * (b : ℝ) →
      (b : ℝ) ≤ 2 * (q : ℝ) * ((d : ℝ) ^ k) ∧
      (a : ℝ) ≤ 2 * (p : ℝ) * c * ((d : ℝ) ^ k)) := by
  refine ⟨?_, fun i j hi _ => FibreSquare.gcd_cost hi, ?_⟩
  · intro q s _
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin q => (1 : ℝ)) s
  intro d k p q D E a b l c C₀ M _ _ hq hD _ ha _ hc hC hM _ hED hDa hEb hcost
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have har : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDa' : (D : ℝ) * a = p * (l : ℝ) := by exact_mod_cast hDa
  have hEb' : (E : ℝ) * b = q * (l : ℝ) := by exact_mod_cast hEb
  have hb' : (b : ℝ) ≤ 2 * (q : ℝ) * (d : ℝ) ^ k := by
    apply FibreSquare.absorb (M := M) (C := C₀) (old := (a : ℝ) * (d : ℝ) ^ k)
      (fresh := (a : ℝ) * b / q - (a : ℝ) * (d : ℝ) ^ k)
      har (Nat.cast_nonneg _) hqr.le hC hM _ le_rfl
    · simpa only [mul_assoc] using hcost
    · rw [add_sub_cancel, mul_div_cancel₀ _ hqr.ne']
  refine ⟨hb', ?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos hqr hDr)
  calc
    (q : ℝ) * D * a = (p : ℝ) * (E * (b : ℝ)) := by
      rw [mul_assoc, hDa', hEb']
      ring
    _ ≤ (p : ℝ) * ((c * D) * (2 * q * (d : ℝ)^k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hED hb' (Nat.cast_nonneg _)
        (mul_nonneg (by linarith) hDr.le)) (Nat.cast_nonneg _)
    _ = _ := by ring

end CurveDML
