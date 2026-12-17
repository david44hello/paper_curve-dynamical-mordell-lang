-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Nat

/-! # Shifted inverse hits

Each prescribed shift has infinitely many points on its inverse curve over
the same field. Finiteness on components of genus greater than one is kept
separate from this elementary orbit argument.
-/

namespace CurveDML

/-- Every value on an infinite forward orbit occurs at a unique time. -/
public theorem wandering_injective {X : Type*} (f : X → X) (a : X)
    (hi : Set.Infinite {y : X | ∃ n : ℕ, f^[n] a = y}) :
    Function.Injective (fun n : ℕ => f^[n] a) := by
  have no_repeat (i j : ℕ) (hij : i < j) (he : f^[i] a = f^[j] a) : False := by
    apply hi
    apply ((Set.finite_Iio j).image (fun n : ℕ => f^[n] a)).subset
    rintro _ ⟨n,rfl⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < j
      · exact ⟨n,hn,rfl⟩
      rw [show n = n-j+j by omega, Function.iterate_add_apply, ← he,
        ← Function.iterate_add_apply]
      exact ih (n-j+i) (by omega)
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => no_repeat j i h he.symm)
    (le_of_not_gt fun h => no_repeat i j h he)

/-- Independent forward iteration is injective as a function of the tuple
of times when every coordinate has infinite orbit. -/
public theorem evalMulti_injective {R : RationalMapSpace} {r : ℕ} (f : Fin r → R.Map)
    (a : Fin r → R.Pt)
    (hi : ∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y}) :
    Function.Injective (fun n => evalMulti R f n a) := by
  intro n m he
  funext i
  apply wandering_injective _ _ (hi i)
  have h := congrFun he i
  simpa only [evalMulti, R.eval_iter] using h

/-- Addition of times is composition of coordinate maps. -/
public theorem evalMulti_add {R : RationalMapSpace} {r : ℕ} (f : Fin r → R.Map)
    (m n : Fin r → ℕ) (a : Fin r → R.Pt) :
    evalMulti R f m (evalMulti R f n a) = evalMulti R f (fun i => m i + n i) a := by
  funext i
  simp only [evalMulti, R.eval_iter, Function.iterate_add_apply]

/-- The set `K` can be taken to be the points over the finitely generated
field of definition. Only closure under the coordinate maps is used here. -/
public theorem shifted_hits_infinite {R : RationalMapSpace} {r : ℕ} (f : Fin r → R.Map)
    (target : Set (Fin r → R.Pt)) (a : Fin r → R.Pt)
    (hr : 1 ≤ r)
    (hi : ∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y})
    (hs : ∀ B : ℕ, ∃ n : Fin r → ℕ, (∀ i, B ≤ n i) ∧ evalMulti R f n a ∈ target)
    (K : Set R.Pt) (ha : ∀ i, a i ∈ K)
    (hf : ∀ i, ∀ x ∈ K, R.eval (f i) x ∈ K) (m : Fin r → ℕ) :
    Set.Infinite {x : Fin r → R.Pt | (∀ i, x i ∈ K) ∧ evalMulti R f m x ∈ target} := by
  intro hfin
  let j : Fin r := ⟨0,hr⟩
  let O (n : Fin r → ℕ) := evalMulti R f n a
  have hpre := hfin.preimage (evalMulti_injective f a hi).injOn
  obtain ⟨B,hB⟩ := (hpre.image (fun n => n j)).bddAbove
  obtain ⟨n,hn,hx⟩ := hs (B + 1 + Finset.univ.sup m)
  have hm (i) : B + 1 + m i ≤ n i :=
    (Nat.add_le_add_left (Finset.le_sup (f := m) (Finset.mem_univ i)) _).trans (hn i)
  let p := fun i => n i - m i
  have hmem : (∀ i, O p i ∈ K) ∧ evalMulti R f m (O p) ∈ target := by
    refine ⟨?_, ?_⟩
    · intro i
      have horbit (t : ℕ) : (R.eval (f i))^[t] (a i) ∈ K := by
        induction t with
        | zero => exact ha i
        | succ t ih => rw [Function.iterate_succ_apply']; exact hf i _ ih
      simpa only [O,evalMulti,R.eval_iter] using horbit (p i)
    · have hadd : (fun i => m i + p i) = n := by
        funext i
        exact Nat.add_sub_of_le (le_trans (Nat.le_add_left _ _) (hm i))
      unfold O
      rwa [evalMulti_add, hadd]
  have hb : p j ≤ B := hB ⟨p,hmem,rfl⟩
  specialize hm j
  dsimp [p] at hb
  omega

/-- Faltings enters only through the finiteness of rational points on each
higher genus component. Finite decomposition and shifting then give a
component of genus at most one at every prescribed inverse time. -/
public theorem low_genus_of_components {R : RationalMapSpace} {r : ℕ} {Y : Type*}
    (f : Fin r → R.Map) (target : Set (Fin r → R.Pt)) (a : Fin r → R.Pt)
    (hr : 1 ≤ r)
    (hi : ∀ i, Set.Infinite {y : R.Pt | ∃ n : ℕ, (R.eval (f i))^[n] (a i) = y})
    (hs : ∀ B : ℕ, ∃ n : Fin r → ℕ, (∀ i, B ≤ n i) ∧ evalMulti R f n a ∈ target)
    (K : Set R.Pt) (ha : ∀ i, a i ∈ K)
    (hf : ∀ i, ∀ x ∈ K, R.eval (f i) x ∈ K)
    (m : Fin r → ℕ) (components : Set Y) (points : Y → Set (Fin r → R.Pt))
    (genus : Y → ℕ) (hfin : components.Finite)
    (cover : ∀ x, evalMulti R f m x ∈ target → ∃ y ∈ components, x ∈ points y)
    (faltings : ∀ y ∈ components, 1 < genus y →
      Set.Finite {x ∈ points y | ∀ i, x i ∈ K}) :
    ∃ y ∈ components, genus y ≤ 1 := by
  by_contra! h
  apply shifted_hits_infinite f target a hr hi hs K ha hf m
  apply (hfin.biUnion (t := fun y => {x ∈ points y | ∀ i, x i ∈ K})
    (fun y hy => faltings y hy (h y hy))).subset
  rintro x ⟨hk,hx⟩
  obtain ⟨y,hy,hxy⟩ := cover x hx
  exact Set.mem_iUnion₂.mpr ⟨y,hy,hxy,hk⟩

end CurveDML
