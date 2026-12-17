-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
public import CurveDML.Proofs.FibreSquareBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Ramification on a normalized fibre square

We use the local multiplicity data, the projection degrees on retained
components and the genus comparison for the map to a new self component.
All counts include multiplicity, except that a sheet is counted only once.
-/

namespace CurveDML.Fibre
open Finset

/-- Sum the local corrections `j - gcd(i,j)` on each fibre. -/
public theorem local_cost {Y Z : Type*} (branch : Finset Y) (fib : Y → Finset Z)
    (e : Z → ℕ) (b : ℕ) (hdeg : ∀ y ∈ branch, ∑ z ∈ fib y, e z = b)
    (he : ∀ y ∈ branch, ∀ z ∈ fib y, 0 < e z) :
    (∑ y ∈ branch, ∑ z ∈ fib y, ∑ w ∈ fib y, (e w - (e z).gcd (e w))) ≤
      b * ∑ y ∈ branch, ∑ z ∈ fib y, (e z - 1) := by
  rw [mul_sum]
  refine sum_le_sum fun y hy => ?_
  calc
    _ ≤ ∑ z ∈ fib y, ∑ w ∈ fib y, e z * (e w - 1) :=
      sum_le_sum fun z hz => sum_le_sum fun _ _ => FibreSquare.gcd_cost (he y hy z hz)
    _ = b * ∑ w ∈ fib y, (e w - 1) := by
      simp_rw [← mul_sum]
      rw [← sum_mul, hdeg y hy]

/-- Convert the retained ordered-pair count over the second projection
into a bound over the first, using their fixed degree ratio. -/
public theorem retained_degree (a b q L : ℕ) (label : Fin b → Fin q) (hb : 0 < b)
    (hdeg : L * b = a * ((univ ×ˢ univ).filter
      (fun p : Fin b × Fin b => label p.1 = label p.2)).card) :
    a * b ≤ q * L := by
  have h := FibreSquare.equal_image_pairs univ univ label (fun _ _ => mem_univ _)
  simp only [card_univ, Fintype.card_fin] at h
  apply Nat.le_of_mul_le_mul_right _ hb
  rw [mul_assoc q L b, hdeg, mul_left_comm q a, mul_assoc a b, ← sq]
  exact Nat.mul_le_mul_left _ h

/-- Old sheets inject into the choices of a first point and of a second
first coordinate over its prescribed image. -/
public theorem old_count {U : Type*} (S : Finset U) (a d k : ℕ)
    (code : U → Fin a × Fin (d^k)) (hinj : Set.InjOn code S) :
    S.card ≤ a * d^k := by
  simpa using card_le_card_of_injOn (t := univ) code (fun _ _ => mem_univ _) hinj

/-- The comparison of the two total degrees in the direction needed to
bound both terms of the ramification estimate by multiples of `a*b`. -/
private theorem compare_deg {D E a b p q l : ℕ} {c : ℝ} (hp : 1 ≤ p) (hE : 1 ≤ E)
    (hD : (D : ℝ) ≤ c * E) (hDa : D*a = p*l) (hEb : E*b = q*l) :
    (b : ℝ) ≤ q * c * a := by
  have hle : (l : ℝ) ≤ D * (a : ℝ) := by
    exact_mod_cast (show l ≤ D*a by rw [hDa]; exact Nat.le_mul_of_pos_left l hp)
  have heq : (E : ℝ)*b = q*(l : ℝ) := by exact_mod_cast hEb
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hE : (0 : ℝ) < E)
  rw [heq]
  calc
    _ ≤ (q : ℝ) * (c * E * a) := mul_le_mul_of_nonneg_left
      (hle.trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- The total bound on a retained set of components using the two
ramification degrees of the original union and the tower formula. -/
public theorem tower_cost {Y Z : Type*} (branch : Finset Y) (fib : Y → Finset Z)
    (e : Z → ℕ) (a b p q D E l Rx R : ℕ) (c G : ℝ)
    (hp : 1 ≤ p) (hE : 1 ≤ E) (hG : 0 ≤ G)
    (hD : (D : ℝ) ≤ c * E) (hDa : D*a = p*l) (hEb : E*b = q*l)
    (hdeg : ∀ y ∈ branch, ∑ z ∈ fib y, e z = b)
    (he : ∀ y ∈ branch, ∀ z ∈ fib y, 0 < e z)
    (hx : (Rx : ℝ) ≤ G * a)
    (hy : ((∑ y ∈ branch, ∑ z ∈ fib y, (e z - 1) : ℕ) : ℝ) ≤ G * b)
    (htower : R ≤ b * Rx +
      ∑ y ∈ branch, ∑ z ∈ fib y, ∑ w ∈ fib y, (e w - (e z).gcd (e w))) :
    (R : ℝ) ≤ G * (1 + q * c) * a * b := by
  let Ry := ∑ y ∈ branch, ∑ z ∈ fib y, (e z - 1)
  have hR : R ≤ b * Rx + b * Ry := htower.trans
    (Nat.add_le_add_left (local_cost branch fib e b hdeg he) _)
  have hR' : (R : ℝ) ≤ b * (Rx : ℝ) + b * (Ry : ℝ) := by exact_mod_cast hR
  have hRy : (Ry : ℝ) ≤ G * (q * c * a) :=
    hy.trans (mul_le_mul_of_nonneg_left (compare_deg hp hE hD hDa hEb) hG)
  linarith only [hR', mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) b),
    mul_le_mul_of_nonneg_left hRy (Nat.cast_nonneg (α := ℝ) b)]

/-- The retained components of depth greater than `k` map with degree `s`
to new self components. The genus bound there pushes down to the required
aggregate inequality on the whole retained square. -/
public theorem fibre_inequality {I : Type*} (S : Finset I)
    (deg ram level : I → ℕ) (a b d k q : ℕ) (C M : ℝ) (hq : 1 ≤ q) (hM : 0 ≤ M)
    (retained : a*b ≤ q * ∑ i ∈ S, deg i)
    (old : (∑ i ∈ S with level i ≤ k, deg i) ≤ a * d^k)
    (cost : ((∑ i ∈ S, ram i : ℕ) : ℝ) ≤ C * a * b)
    (fresh : ∀ i ∈ S, k < level i →
      ∃ s A g : ℕ, deg i = s*A ∧
        (s : ℤ) * (2 * (g : ℤ) - 2) ≤ (ram i : ℤ) ∧
        M * A ≤ ((2 * (g : ℤ) - 2 : ℤ) : ℝ)) :
    M * ((a : ℝ)*b/q - a*(d : ℝ)^k) ≤ C * a * b := by
  classical
  let new := S.filter (fun i => ¬level i ≤ k)
  have hr : (a : ℝ)*b/q ≤ ((∑ i ∈ S, deg i : ℕ) : ℝ) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hq : (0 : ℝ) < q)).mpr
    rw [mul_comm _ (q : ℝ)]
    exact_mod_cast retained
  have hdecomp : (∑ i ∈ S, deg i) ≤ a*d^k + ∑ i ∈ new, deg i := by
    rw [← sum_filter_add_sum_filter_not S (fun i => level i ≤ k) deg]
    exact Nat.add_le_add_right old _
  have hd : (a : ℝ)*b/q - a*(d : ℝ)^k ≤ ((∑ i ∈ new, deg i : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add,add_comm]
    exact hr.trans (by exact_mod_cast hdecomp)
  refine (mul_le_mul_of_nonneg_left hd hM).trans ?_
  rw [Nat.cast_sum, mul_sum]
  have he : (∑ i ∈ new, (ram i : ℝ)) ≤ ((∑ i ∈ S, ram i : ℕ) : ℝ) := by
    exact_mod_cast (sum_le_sum_of_subset (f := ram) (filter_subset _ S))
  refine le_trans (sum_le_sum ?_) (he.trans cost)
  intro i hi
  obtain ⟨hi',hk⟩ := mem_filter.mp hi
  obtain ⟨s,A,g,hdeg,hram,hg⟩ := fresh i hi' (lt_of_not_ge hk)
  rw [hdeg,Nat.cast_mul,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) s)).trans
  exact_mod_cast hram

end CurveDML.Fibre
