-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
public import CurveDML.Proofs.HeightsAndDML
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Comparable degrees and coordinate escape from the height hypotheses -/

namespace CurveDML

/-- All hits, including the early ones, have comparable degrees. The constant
is uniform because there are only finitely many ordered pairs of coordinates. -/
public theorem comparable_of_height {R : RationalMapSpace} {r : ℕ}
    (f : Fin r → R.Map) (target : Set (Fin r → R.Pt)) (a : Fin r → R.Pt)
    (hd : ∀ i, 2 ≤ R.deg (f i))
    (hi : ∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y})
    (hdata : ∃ (h₁ : R.Pt → ℝ) (B α β : ℝ),
      0 < α ∧ 0 ≤ β ∧
      (∀ x : R.Pt, B ≤ h₁ x) ∧
      (∀ i : Fin r, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧ HasHeightScaling (R.eval (f i)) h₁ (R.deg (f i)) Cᵢ) ∧
      (∀ i : Fin r, HasOrbitNorthcott (R.eval (f i)) h₁ (a i)) ∧
      (∀ x ∈ target, ∀ i j : Fin r, h₁ (x i) ≤ α * h₁ (x j) + β)) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ n, evalMulti R f n a ∈ target →
      IsComparableTuple (fun i => R.deg (f i)) c n := by
  classical
  obtain ⟨h,_,α,β,hα,hβ,_,hs,hn,hcmp⟩ := hdata
  choose C hc hscale using hs
  let d (i : Fin r) := R.deg (f i)
  have hcanon := proof_sec_8_and_9_heights_finiteness_and_dml_structure.1
  choose H hfun herr hlow hpos using
    (fun i => hcanon R.Pt (R.eval (f i)) h (d i) (C i) (hd i) (hc i) (hscale i))
  let A (i : Fin r) := H i (a i)
  let E (i : Fin r) := C i / ((d i : ℝ) - 1)
  have ha (i) : 0 < A i := hpos i _ (hn i) (hi i)
  have hd1 (i) : (1 : ℝ) < d i := by exact_mod_cast (show 1 < d i from hd i)
  have he (i) : 0 ≤ E i := div_nonneg (hc i) (sub_nonneg.mpr (hd1 i).le)
  let ratio (p : Fin r × Fin r) :=
    (α * A p.2 + (α * E p.2 + β + E p.1)) / A p.1
  obtain ⟨K,hK⟩ := (Set.finite_range ratio).bddAbove
  refine ⟨max K 1, le_max_right _ _, ?_⟩
  intro n hx i j
  have hi' (k : Fin r) :
      |h (evalMulti R f n a k) - (d k : ℝ)^(n k) * A k| ≤ E k := by
    rw [evalMulti, R.eval_iter]
    exact herr k _ _
  have hu : α * A j + (α * E j + β + E i) ≤ max K 1 * A i := by
    apply (div_le_iff₀ (ha i)).mp
    exact le_trans (hK (show ratio (i,j) ∈ Set.range ratio from ⟨(i,j),rfl⟩)) (le_max_left _ _)
  have hb := one_le_pow₀ (n := n j) (hd1 j).le
  have hcost : 0 ≤ α * E j + β + E i :=
    add_nonneg (add_nonneg (mul_nonneg hα.le (he j)) hβ) (he i)
  change (d i : ℝ)^n i ≤ max K 1 * (d j : ℝ)^n j
  apply le_of_mul_le_mul_right _ (ha i)
  linarith only [(abs_le.mp (hi' i)).1, hcmp _ hx i j,
    mul_le_mul_of_nonneg_left (abs_le.mp (hi' j)).2 hα.le,
    mul_le_mul_of_nonneg_right hb hcost,
    mul_le_mul_of_nonneg_left hu (zero_le_one.trans hb)]

/-- Infinite hits escape every coordinate bound. This uses no geometric
assumption beyond the height hypotheses in the preceding theorem. -/
public theorem bounded_coord_of_comparable {R : RationalMapSpace} {r : ℕ}
    (f : Fin r → R.Map) (target : Set (Fin r → R.Pt)) (a : Fin r → R.Pt)
    (hd : ∀ i, 2 ≤ R.deg (f i))
    (hcmp : ∃ c : ℝ, 1 ≤ c ∧ ∀ n, evalMulti R f n a ∈ target →
      IsComparableTuple (fun i => R.deg (f i)) c n)
    (hbounded : ¬ (∀ B : ℕ, ∃ n : Fin r → ℕ, (∀ i, B ≤ n i) ∧ evalMulti R f n a ∈ target)) :
    Set.Finite {n : Fin r → ℕ | evalMulti R f n a ∈ target} := by
  by_contra hinf
  obtain ⟨c,hc,cmp⟩ := hcmp
  let e := Set.Infinite.natEmbedding {n : Fin r → ℕ | evalMulti R f n a ∈ target} hinf
  let seq (m : ℕ) := (e m).val
  have hinj : Function.Injective seq := Subtype.val_injective.comp e.injective
  have escape := (proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.2.2.1
    r (fun i => R.deg (f i)) c seq hd hc hinj (fun m => cmp _ (e m).property)).1
  apply hbounded
  intro B
  obtain ⟨m,hm⟩ := escape B
  exact ⟨seq m, hm m le_rfl, (e m).property⟩

end CurveDML
