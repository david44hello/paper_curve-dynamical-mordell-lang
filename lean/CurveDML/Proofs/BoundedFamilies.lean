-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
public import CurveDML.Proofs.HeightsAndDML
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # From projection bounds to finitely many inverse curves

The finite test sets are constructed from point heights. They are not part
of the hypotheses. A curve is represented by its actual set of points.
-/

namespace CurveDML

/-- Picking one point per test fibre separates curves as soon as the number
of distinct tested first coordinates exceeds the intersection bound. -/
public theorem finite_by_test_fibres {X : Type*} {N B : ℕ}
    (fam : Set (Set (Fin 2 → X))) (z : Fin N → X) (hz : Function.Injective z)
    (hN : B < N)
    (dominates : ∀ Y ∈ fam, ∀ j, ∃ p ∈ Y, p 0 = z j)
    (finite_values : ∀ j, Set.Finite {w | ∃ Y ∈ fam, ∃ p ∈ Y, p 0 = z j ∧ p 1 = w})
    (bezout : ∀ Y ∈ fam, ∀ Z ∈ fam, Y ≠ Z →
      (Y ∩ Z).Finite ∧ (Y ∩ Z).ncard ≤ B) :
    fam.Finite := by
  classical
  let W := fun j => {w | ∃ Y ∈ fam, ∃ p ∈ Y, p 0 = z j ∧ p 1 = w}
  have avail (Y : fam) (j : Fin N) : ∃ p ∈ Y.val, p 0 = z j :=
    dominates _ Y.property j
  choose p hp hz' using avail
  let _ : ∀ j, Finite (W j) := fun j => (finite_values j).to_subtype
  let select (Y : fam) (j : Fin N) : W j :=
    ⟨p Y j 1, Y.val, Y.property, p Y j, hp Y j, hz' Y j, rfl⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective select
  intro Y Z he
  apply Subtype.ext
  by_contra hne
  obtain ⟨hfin,hle⟩ := bezout Y.val Y.property Z.val Z.property hne
  have hsub : Set.range (p Y) ⊆ Y.val ∩ Z.val := by
    rintro _ ⟨j,rfl⟩
    have eq : p Y j = p Z j := funext (Fin.forall_fin_two.mpr
      ⟨(hz' Y j).trans (hz' Z j).symm, congrArg Subtype.val (congrFun he j)⟩)
    exact ⟨hp Y j,eq.symm ▸ hp Z j⟩
  have hinj : Function.Injective (p Y) := by
    intro i j h
    exact hz ((hz' Y i).symm.trans ((congrFun h 0).trans (hz' Y j)))
  have hc := (Set.ncard_le_ncard hsub hfin).trans hle
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin] at hc
  exact hN.not_ge hc

/-- Height bound above one fixed first coordinate. -/
private theorem second_height_bound {D E Hx Hy hx hy A B α β c : ℝ}
    (hD0 : 0 ≤ D) (hD : D ≤ c * E) (hE : 1 ≤ E) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hcomp : hy ≤ α * hx + β)
    (h₁ : hx ≤ D * Hx + A) (h₂ : E * Hy ≤ hy + B) :
    Hy ≤ α * c * |Hx| + (α * A + β + B) := by
  have hd0 : 0 ≤ α * A + β + B :=
    add_nonneg (add_nonneg (mul_nonneg ha hA) hb) hB
  have hd : D * Hx ≤ c * E * |Hx| := by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hD0).trans
      (mul_le_mul_of_nonneg_right hD (abs_nonneg _))
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hE)
  linarith only [hcomp,h₂,mul_le_mul_of_nonneg_left h₁ ha,
    mul_le_mul_of_nonneg_left hd ha,mul_le_mul_of_nonneg_right hE hd0]

/-- For each tuple, the bounded set of points above each test coordinate
contains all conjugates. Northcott and the height comparison on the target
bound the possible second coordinates across *all* comparable tuples. -/
public theorem finite_bounded_family {R : RationalMapSpace}
    (f : Fin 2 → R.Map) (target : Set (Fin 2 → R.Pt))
    (fam : (Fin 2 → ℕ) → Set (Set (Fin 2 → R.Pt)))
    (hd : ∀ i, 2 ≤ R.deg (f i)) (c : ℝ) (B N : ℕ)
    (z : Fin N → R.Pt) (hz : Function.Injective z) (hN : 2*B^2 < N)
    (h : R.Pt → ℝ) (C : Fin 2 → ℝ) (α β : ℝ)
    (hC : ∀ i, 0 ≤ C i) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (scaling : ∀ i, HasHeightScaling (R.eval (f i)) h (R.deg (f i)) (C i))
    (cmp : ∀ p ∈ target, h (p 1) ≤ α * h (p 0) + β)
    (conjugates : R.Pt → Set R.Pt)
    (northcott : ∀ H : ℝ, Set.Finite {x | (conjugates x).Finite ∧
      (conjugates x).ncard ≤ B ∧ h x ≤ H})
    (images : ∀ n, ∀ Y ∈ fam n, ∀ p ∈ Y, evalMulti R f n p ∈ target)
    (dom : ∀ n, ∀ Y ∈ fam n, ∀ j, ∃ p ∈ Y, p 0 = z j)
    (fibres : ∀ n, IsComparableTuple (fun i => R.deg (f i)) c n →
      ∀ j, ∃ F : Set R.Pt, F.Finite ∧ F.ncard ≤ B ∧
        ∀ Y ∈ fam n, ∀ p ∈ Y, p 0 = z j → conjugates (p 1) ⊆ F)
    (bezout : ∀ n, IsComparableTuple (fun i => R.deg (f i)) c n →
      ∀ m, IsComparableTuple (fun i => R.deg (f i)) c m →
      ∀ Y ∈ fam n, ∀ Z ∈ fam m, Y ≠ Z →
        (Y ∩ Z).Finite ∧ (Y ∩ Z).ncard ≤ 2*B^2) :
    Set.Finite {Y | ∃ n, IsComparableTuple (fun i => R.deg (f i)) c n ∧ Y ∈ fam n} := by
  classical
  have canon := proof_sec_8_and_9_heights_finiteness_and_dml_structure.1
  let d (i : Fin 2) := R.deg (f i)
  choose H _hfun herr _hlow _hpos using
    (fun i => canon R.Pt (R.eval (f i)) h (d i) (C i) (hd i) (hC i) (scaling i))
  let E (i : Fin 2) := C i / ((d i : ℝ) - 1)
  have hd1 (i) : (1 : ℝ) < d i := by exact_mod_cast (show 1 < d i from hd i)
  have he (i) : 0 ≤ E i := div_nonneg (hC i) (sub_nonneg.mpr (hd1 i).le)
  apply finite_by_test_fibres _ z hz hN
  · rintro Y ⟨n,_,hY⟩ j
    exact dom n Y hY j
  · intro j
    apply (northcott (α * c * |H 0 (z j)| + (α * E 0 + β + E 1) + E 1)).subset
    rintro _ ⟨Y,⟨n,hcmp,hY⟩,p,hp,hz',rfl⟩
    obtain ⟨F,hF,hcard,hinc⟩ := fibres n hcmp j
    have hsub := hinc Y hY p hp hz'
    refine ⟨hF.subset hsub, (Set.ncard_le_ncard hsub hF).trans hcard, ?_⟩
    have hstep (i : Fin 2) :
        |h (evalMulti R f n p i) - (d i : ℝ)^n i * H i (p i)| ≤ E i := by
      rw [evalMulti, R.eval_iter]
      exact herr i _ _
    have h₁ := (abs_le.mp (hstep 0)).2
    have h₂ := (abs_le.mp (hstep 1)).1
    have hbound : H 1 (p 1) ≤ α * c * |H 0 (p 0)| + (α * E 0 + β + E 1) :=
      second_height_bound (pow_nonneg (Nat.cast_nonneg _) _) (hcmp 0 1) (one_le_pow₀ (hd1 1).le) hα hβ (he 0) (he 1)
        (cmp _ (images n Y hY p hp)) (by linarith only [h₁]) (by linarith only [h₂])
    rw [hz'] at hbound
    have hzero := (abs_le.mp (herr 1 (p 1) 0)).2
    simp only [Function.iterate_zero_apply,pow_zero,one_mul] at hzero
    change h (p 1) - H 1 (p 1) ≤ E 1 at hzero
    linarith only [hzero,hbound]
  · rintro Y ⟨n,hn,hY⟩ Z ⟨m,hm,hZ⟩
    exact bezout n hn m hm Y hY Z hZ

end CurveDML
