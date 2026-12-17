-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
public import CurveDML.Proofs.HeightComparison
public import CurveDML.Proofs.ShiftedHits

/-! # From low-genus inverse components to a positive period

Components here are actual subsets and periodicity is equality of images.
This version isolates the finiteness input for the bounded-genus components,
the genus bound for curves with infinitely many rational points and the
height comparison hypotheses.
-/

namespace CurveDML

/-- A component mapping onto the target at two strictly ordered times
yields a positive period by subtracting the two time tuples. -/
public theorem difference_period {R : RationalMapSpace} {r : ℕ} (f : Fin r → R.Map)
    (target Y : Set (Fin r → R.Pt)) (n m : Fin r → ℕ)
    (hlt : ∀ i, n i < m i)
    (hn : evalMulti R f n '' Y = target) (hm : evalMulti R f m '' Y = target) :
    evalMulti R f (fun i => m i - n i) '' target = target := by
  have add : (fun i => m i - n i + n i) = m := funext fun i => Nat.sub_add_cancel (hlt i).le
  calc
    _ = evalMulti R f (fun i => m i - n i) '' (evalMulti R f n '' Y) := by rw [hn]
    _ = evalMulti R f m '' Y := by
      rw [Set.image_image]
      apply Set.image_congr
      intro x _
      rw [evalMulti_add, add]
    _ = target := hm

/-- Extract a repeated component along comparable times. -/
public theorem periodic_of_cofinal_hits {R : RationalMapSpace} {r : ℕ}
    (f : Fin r → R.Map) (target : Set (Fin r → R.Pt)) (a : Fin r → R.Pt)
    (hr : 1 ≤ r) (hd : ∀ i, 2 ≤ R.deg (f i))
    (hi : ∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y})
    (cofinal : ∀ B : ℕ, ∃ n : Fin r → ℕ, (∀ i, B ≤ n i) ∧ evalMulti R f n a ∈ target)
    (K : Set R.Pt) (ha : ∀ i, a i ∈ K)
    (hf : ∀ i, ∀ x ∈ K, R.eval (f i) x ∈ K)
    (components : (Fin r → ℕ) → Set (Set (Fin r → R.Pt)))
    (genus : Set (Fin r → R.Pt) → ℕ)
    (finite_fibres : ∀ m, (components m).Finite)
    (cover : ∀ m x, evalMulti R f m x ∈ target → ∃ Y ∈ components m, x ∈ Y)
    (onto : ∀ m, ∀ Y ∈ components m, evalMulti R f m '' Y = target)
    (faltings : ∀ m, ∀ Y ∈ components m, 1 < genus Y →
      Set.Finite {x ∈ Y | ∀ i, x i ∈ K})
    (bounded_family : ∀ c : ℝ, 1 ≤ c →
      Set.Finite {Y | ∃ m, IsComparableTuple (fun i => R.deg (f i)) c m ∧
        Y ∈ components m ∧ genus Y ≤ 1}) :
    ∃ t : Fin r → ℕ, (∀ i, 0 < t i) ∧ evalMulti R f t '' target = target := by
  obtain ⟨c,seq,hc,hinj,_,hcmp⟩ :=
    proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.2.2.2.1 r _ hr hd
  have low (n : ℕ) : ∃ Y ∈ components (seq n), genus Y ≤ 1 :=
    low_genus_of_components f target a hr hi cofinal K ha hf (seq n) (components (seq n))
      id genus (finite_fibres _) (cover _) (faltings _)
  choose Y hY hg using low
  have pigeon := (proof_sec_8_and_9_heights_finiteness_and_dml_structure.2.2.2.1
    r _ c seq hd hc hinj hcmp).2
  obtain ⟨k,l,he,hlt⟩ := pigeon _ _ Y (bounded_family c hc)
    (fun n => ⟨seq n, hcmp n, hY n, hg n⟩)
  exact ⟨fun i => seq l i - seq k i, fun i => Nat.sub_pos_of_lt (hlt i),
    difference_period f target (Y k) _ _ hlt (onto _ _ (hY k))
      (by rw [he]; exact onto _ _ (hY l))⟩

/-- Independent orbit times in the case of finite low-genus families.
The geometric data are stated on sets of points. No condition on the set
of hitting times, or on the existence of a period, is assumed. -/
public theorem independent_of_inverse_finiteness {R : RationalMapSpace} {r : ℕ}
    (f : Fin r → R.Map) (target : Set (Fin r → R.Pt)) (a : Fin r → R.Pt)
    (hr : 1 ≤ r) (hd : ∀ i, 2 ≤ R.deg (f i))
    (hi : ∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y})
    (K : Set R.Pt) (ha : ∀ i, a i ∈ K)
    (hf : ∀ i, ∀ x ∈ K, R.eval (f i) x ∈ K)
    (components : (Fin r → ℕ) → Set (Set (Fin r → R.Pt)))
    (genus : Set (Fin r → R.Pt) → ℕ)
    (finite_fibres : ∀ m, (components m).Finite)
    (cover : ∀ m x, evalMulti R f m x ∈ target → ∃ Y ∈ components m, x ∈ Y)
    (onto : ∀ m, ∀ Y ∈ components m, evalMulti R f m '' Y = target)
    (faltings : ∀ m, ∀ Y ∈ components m, 1 < genus Y →
      Set.Finite {x ∈ Y | ∀ i, x i ∈ K})
    (bounded_family : ∀ c : ℝ, 1 ≤ c →
      Set.Finite {Y | ∃ m, IsComparableTuple (fun i => R.deg (f i)) c m ∧
        Y ∈ components m ∧ genus Y ≤ 1})
    (period_degrees : ∀ t, (∀ i, 0 < t i) → evalMulti R f t '' target = target →
      ∀ i j, R.deg (f i) ^ t i = R.deg (f j) ^ t j)
    (hdata : ∃ (h₁ : R.Pt → ℝ) (B α β : ℝ),
      0 < α ∧ 0 ≤ β ∧
      (∀ x : R.Pt, B ≤ h₁ x) ∧
      (∀ i : Fin r, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧ HasHeightScaling (R.eval (f i)) h₁ (R.deg (f i)) Cᵢ) ∧
      (∀ i : Fin r, HasOrbitNorthcott (R.eval (f i)) h₁ (a i)) ∧
      (∀ x ∈ target, ∀ i j : Fin r, h₁ (x i) ≤ α * h₁ (x j) + β)) :
    IsFiniteUnionBasicHitSets {n | evalMulti R f n a ∈ target} ∧
      (Set.Infinite {n | evalMulti R f n a ∈ target} →
      ∃ t : Fin r → ℕ, (∀ i, 0 < t i) ∧ evalMulti R f t '' target = target) := by
  classical
  have cmp := comparable_of_height f target a hd hi hdata
  by_cases cofinal : ∀ B : ℕ, ∃ n : Fin r → ℕ, (∀ i, B ≤ n i) ∧ evalMulti R f n a ∈ target
  · obtain ⟨t,ht,he⟩ := periodic_of_cofinal_hits f target a hr hd hi cofinal K ha hf
      components genus finite_fibres cover onto faltings bounded_family
    obtain ⟨c,_,hc⟩ := cmp
    refine ⟨finite_basic_of_comparable _ t c _ hr hd ht (period_degrees t ht he) ?_ hc,
      fun _ => ⟨t,ht,he⟩⟩
    intro n hn
    have hx := Set.mem_image_of_mem (evalMulti R f t)
      (show evalMulti R f n a ∈ target from hn)
    rw [he, evalMulti_add] at hx
    simpa only [Set.mem_ofPred_eq, Nat.add_comm] using hx
  · have hfin := bounded_coord_of_comparable f target a hd cmp cofinal
    exact ⟨finite_basic_of_finite hfin, fun h => (h hfin).elim⟩

/-- For a diagonal target the same method gives a common iterate without
height comparison. An infinite intersection directly supplies cofinal hits. -/
public theorem common_iterate_of_inverse_finiteness {R : RationalMapSpace}
    (f : Fin 2 → R.Map) (a : Fin 2 → R.Pt)
    (hd : ∀ i, 2 ≤ R.deg (f i))
    (hi : Set.Infinite ({y : R.Pt | ∃ n : ℕ, (R.eval (f 0))^[n] (a 0) = y} ∩
                       {y : R.Pt | ∃ n : ℕ, (R.eval (f 1))^[n] (a 1) = y}))
    (K : Set R.Pt) (ha : ∀ i, a i ∈ K)
    (hf : ∀ i, ∀ x ∈ K, R.eval (f i) x ∈ K)
    (components : (Fin 2 → ℕ) → Set (Set (Fin 2 → R.Pt)))
    (genus : Set (Fin 2 → R.Pt) → ℕ)
    (finite_fibres : ∀ m, (components m).Finite)
    (cover : ∀ m x, evalMulti R f m x ∈ {x | x 0 = x 1} → ∃ Y ∈ components m, x ∈ Y)
    (onto : ∀ m, ∀ Y ∈ components m, evalMulti R f m '' Y = {x | x 0 = x 1})
    (faltings : ∀ m, ∀ Y ∈ components m, 1 < genus Y →
      Set.Finite {x ∈ Y | ∀ i, x i ∈ K})
    (bounded_family : ∀ c : ℝ, 1 ≤ c →
      Set.Finite {Y | ∃ m, IsComparableTuple (fun i => R.deg (f i)) c m ∧
        Y ∈ components m ∧ genus Y ≤ 1}) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ R.iter (f 0) k = R.iter (f 1) l := by
  let diag := {x : Fin 2 → R.Pt | x 0 = x 1}
  have infinite_orbits : ∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y} :=
    Fin.forall_fin_two.mpr ⟨hi.mono Set.inter_subset_left, hi.mono Set.inter_subset_right⟩
  have cofinal (B : ℕ) : ∃ n : Fin 2 → ℕ, (∀ i, B ≤ n i) ∧ evalMulti R f n a ∈ diag := by
    let orbit (i : Fin 2) (n : ℕ) := (R.eval (f i))^[n] (a i)
    obtain ⟨y,⟨⟨k,hk⟩,⟨l,hl⟩⟩,hout⟩ := hi.exists_notMem_finite
      (((Set.finite_Iio B).image (orbit 0)).union ((Set.finite_Iio B).image (orbit 1)))
    have hk' : B ≤ k := le_of_not_gt fun h => hout (Or.inl ⟨k,h,hk⟩)
    have hl' : B ≤ l := le_of_not_gt fun h => hout (Or.inr ⟨l,h,hl⟩)
    refine ⟨(fun i => if i = 0 then k else l), Fin.forall_fin_two.mpr ⟨hk',hl'⟩,?_⟩
    simp only [diag, Set.mem_ofPred_eq, evalMulti, R.eval_iter, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]
    exact hk.trans hl.symm
  obtain ⟨t,ht,he⟩ := periodic_of_cofinal_hits f diag a (by decide) hd infinite_orbits
    cofinal K ha hf components genus finite_fibres cover onto faltings bounded_family
  refine ⟨t 0,t 1,ht 0,ht 1,R.eval_ext _ _ ?_⟩
  intro x
  have hmem := Set.mem_image_of_mem (evalMulti R f t)
    (show (fun _ : Fin 2 => x) ∈ diag from rfl)
  rw [he] at hmem
  exact hmem

end CurveDML
