-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Proofs: Tree Transitions `J_{k,n}`, `2^{-k}` Prefix Bound, Eq. (7), and Kernel Stabilization

Proves the unconditional pure-Mathlib core engine
`CurveDML.proof_sec_3_tree_transitions_prefix_bound_and_kernel_stabilization`:
1. Doubly-stochastic preservation, uniform `2^{-k}` prefix bound, and telescoping expected
   discrepancy bound (Equation (7)) for `treeJ k K`;
2. Group-invariance preservation under `treeJ k K`;
3. Normal-kernel orbit count upper bound `≤ |G_k|` and orbit stabilization depth `L` in
   an inverse monodromy tower, forcing `G_n`-invariant prefix laws to depend only on the
   length-`L` input prefix.
-/

public section

open scoped BigOperators

namespace CurveDML

private lemma isStochastic_id {V : Type*} [Fintype V] [DecidableEq V] :
    IsStochastic (fun u v : V => if u = v then (1 : ℝ) else 0) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp

private lemma isDoublyStochastic_id {V : Type*} [Fintype V] [DecidableEq V] :
    IsDoublyStochastic (fun u v : V => if u = v then (1 : ℝ) else 0) := by
  refine ⟨isStochastic_id, fun v => ?_⟩
  simp

private lemma isDoublyStochastic_lazy {V : Type*} [Fintype V] [DecidableEq V]
    {K : V → V → ℝ} (hK : IsDoublyStochastic K) :
    IsDoublyStochastic (lazyKernel K) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u v
    unfold lazyKernel
    have h1 : (0 : ℝ) ≤ if u = v then 1 else 0 := by split_ifs <;> norm_num
    have h2 : 0 ≤ K u v := hK.1.1 u v
    linarith
  · intro u
    unfold lazyKernel
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK.1.2 u]
    simp
    ring
  · intro v
    unfold lazyKernel
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hK.2 v]
    simp
    ring

private lemma isDoublyStochastic_matMul {V : Type*} [Fintype V]
    {A B : V → V → ℝ} (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) :
    IsDoublyStochastic (matMul A B) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u w
    unfold matMul
    exact Finset.sum_nonneg (fun v _ => mul_nonneg (hA.1.1 u v) (hB.1.1 v w))
  · intro u
    unfold matMul
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hB.1.2, mul_one]
    exact hA.1.2 u
  · intro w
    unfold matMul
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hA.2, one_mul]
    exact hB.2 w

private lemma isDoublyStochastic_composeLazy {V : Type*} [Fintype V] [DecidableEq V]
    (Ks : List (V → V → ℝ)) (hKs : ∀ K ∈ Ks, IsDoublyStochastic K) :
    IsDoublyStochastic (composeLazy Ks) := by
  induction Ks with
  | nil => exact isDoublyStochastic_id
  | cons K Ks ih =>
    simp only [composeLazy]
    exact isDoublyStochastic_matMul
      (isDoublyStochastic_lazy (hKs K (by simp)))
      (ih (fun L hL => hKs L (by simp [hL])))

private lemma expectedDiscrepancy_id {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ) :
    expectedDiscrepancy (fun u v : V => if u = v then (1 : ℝ) else 0) φ = 0 := by
  unfold expectedDiscrepancy
  have hzero : (∑ u : V, ∑ v : V, (if u = v then (1 : ℝ) else 0) * |φ u - φ v|) = 0 := by
    refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))
    split_ifs with h
    · subst h; simp
    · simp
  rw [hzero, zero_div]

private lemma expectedDiscrepancy_lazy_le {V : Type*} [Fintype V] [DecidableEq V]
    {K : V → V → ℝ} (hK : IsDoublyStochastic K) (φ : V → ℝ) :
    expectedDiscrepancy (lazyKernel K) φ ≤ expectedDiscrepancy K φ := by
  unfold expectedDiscrepancy lazyKernel
  have hcard : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
  refine div_le_div_of_nonneg_right ?_ hcard
  have hsum_nonneg : 0 ≤ ∑ u : V, ∑ v : V, K u v * |φ u - φ v| :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg (fun v _ =>
      mul_nonneg (hK.1.1 u v) (abs_nonneg _)))
  have hEq :
      (∑ u : V, ∑ v : V, ((1 / 2 : ℝ) * (if u = v then 1 else 0) + (1 / 2 : ℝ) * K u v) *
        |φ u - φ v|) =
      (1 / 2 : ℝ) * (∑ u : V, ∑ v : V, K u v * |φ u - φ v|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]; ring
  rw [hEq]
  linarith

private lemma expectedDiscrepancy_matMul_le {V : Type*} [Fintype V]
    {A B : V → V → ℝ} (hA : IsDoublyStochastic A) (hB : IsDoublyStochastic B) (φ : V → ℝ) :
    expectedDiscrepancy (matMul A B) φ ≤
      expectedDiscrepancy A φ + expectedDiscrepancy B φ := by
  unfold expectedDiscrepancy matMul
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    (∑ u : V, ∑ w : V, (∑ v : V, A u v * B v w) * |φ u - φ w|)
        = ∑ u : V, ∑ w : V, ∑ v : V, (A u v * B v w) * |φ u - φ w| := by
            simp_rw [Finset.sum_mul]
    _ ≤ ∑ u : V, ∑ w : V, ∑ v : V, (A u v * B v w) * (|φ u - φ v| + |φ v - φ w|) := by
            refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun w _ =>
              Finset.sum_le_sum (fun v _ => ?_)))
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA.1.1 u v) (hB.1.1 v w))
            calc
              |φ u - φ w| = |(φ u - φ v) + (φ v - φ w)| := by ring_nf
              _ ≤ |φ u - φ v| + |φ v - φ w| := abs_add_le _ _
    _ = (∑ u : V, ∑ w : V, ∑ v : V, A u v * B v w * |φ u - φ v|) +
        (∑ u : V, ∑ w : V, ∑ v : V, A u v * B v w * |φ v - φ w|) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
    _ = (∑ u : V, ∑ v : V, A u v * |φ u - φ v|) +
        (∑ v : V, ∑ w : V, B v w * |φ v - φ w|) := by
            congr 1
            · refine Finset.sum_congr rfl (fun u _ => ?_)
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              calc
                (∑ w : V, A u v * B v w * |φ u - φ v|)
                    = A u v * |φ u - φ v| * (∑ w : V, B v w) := by
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl (fun w _ => by ring)
                _ = A u v * |φ u - φ v| := by rw [hB.1.2 v, mul_one]
            · rw [Finset.sum_comm]
              trans (∑ w : V, ∑ v : V, (∑ u : V, A u v) * B v w * |φ v - φ w|)
              · refine Finset.sum_congr rfl (fun w _ => ?_)
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun v _ => ?_)
                rw [Finset.sum_mul, Finset.sum_mul]
              · simp_rw [hA.2, one_mul]
                exact Finset.sum_comm

private lemma expectedDiscrepancy_composeLazy_le {V : Type*} [Fintype V] [DecidableEq V]
    (Ks : List (V → V → ℝ)) (hKs : ∀ K ∈ Ks, IsDoublyStochastic K) (φ : V → ℝ) :
    expectedDiscrepancy (composeLazy Ks) φ ≤
      (Ks.map (fun K => expectedDiscrepancy K φ)).sum := by
  induction Ks with
  | nil =>
    simp [composeLazy, expectedDiscrepancy_id]
  | cons K Ks ih =>
    simp only [composeLazy, List.map_cons, List.sum_cons]
    have hK : IsDoublyStochastic K := hKs K (by simp)
    have hrest : IsDoublyStochastic (composeLazy Ks) :=
      isDoublyStochastic_composeLazy Ks (fun L hL => hKs L (by simp [hL]))
    have h1 := expectedDiscrepancy_matMul_le (isDoublyStochastic_lazy hK) hrest φ
    have h2 := expectedDiscrepancy_lazy_le hK φ
    have h3 := ih (fun L hL => hKs L (by simp [hL]))
    linarith

private lemma composeLazy_preserves_coord {d n : ℕ} (r : Fin n)
    (Ks : List (TreeSheet d n → TreeSheet d n → ℝ))
    (hnonneg : ∀ K ∈ Ks, ∀ u v, 0 ≤ K u v)
    (hpres : ∀ K ∈ Ks, ∀ u v, 0 < K u v → v r = u r) :
    ∀ u v, 0 < composeLazy Ks u v → v r = u r := by
  induction Ks with
  | nil =>
    intro u v hpos
    simp only [composeLazy] at hpos
    split_ifs at hpos with huv
    · subst huv; rfl
    · linarith
  | cons K Ks ih =>
    intro u v hpos
    simp only [composeLazy, matMul] at hpos
    have hterm_nonneg : ∀ y : TreeSheet d n, 0 ≤ lazyKernel K u y * composeLazy Ks y v := by
      intro y
      have h1 : 0 ≤ lazyKernel K u y := by
        unfold lazyKernel
        have hI : (0 : ℝ) ≤ if u = y then 1 else 0 := by split_ifs <;> norm_num
        linarith [hnonneg K (List.mem_cons_self ..) u y]
      have h2 : 0 ≤ composeLazy Ks y v := by
        clear hpos h1
        have hnonneg_all : ∀ (Ls : List (TreeSheet d n → TreeSheet d n → ℝ)),
            (∀ L ∈ Ls, ∀ a b, 0 ≤ L a b) → ∀ a b, 0 ≤ composeLazy Ls a b := by
          intro Ls
          induction Ls with
          | nil => intro _ a b; simp only [composeLazy]; split_ifs <;> norm_num
          | cons L Ls ih2 =>
            intro hLs a b
            simp only [composeLazy, matMul]
            refine Finset.sum_nonneg (fun z _ => mul_nonneg ?_
              (ih2 (fun M hM => hLs M (List.mem_cons_of_mem _ hM)) z b))
            unfold lazyKernel
            have hI : (0 : ℝ) ≤ if a = z then 1 else 0 := by split_ifs <;> norm_num
            linarith [hLs L (List.mem_cons_self ..) a z]
        exact hnonneg_all Ks (fun M hM => hnonneg M (List.mem_cons_of_mem _ hM)) y v
      exact mul_nonneg h1 h2
    obtain ⟨y, _, hypos⟩ : ∃ y ∈ (Finset.univ : Finset (TreeSheet d n)),
        0 < lazyKernel K u y * composeLazy Ks y v := by
      by_contra hall
      push Not at hall
      have hle : (∑ y : TreeSheet d n, lazyKernel K u y * composeLazy Ks y v) ≤ 0 :=
        Finset.sum_nonpos (fun y hy => hall y hy)
      linarith
    have h2 : 0 < composeLazy Ks y v := by
      by_contra hle
      push Not at hle
      have h1 : 0 ≤ lazyKernel K u y := by
        unfold lazyKernel
        have hI : (0 : ℝ) ≤ if u = y then 1 else 0 := by split_ifs <;> norm_num
        linarith [hnonneg K (by simp) u y]
      have : lazyKernel K u y * composeLazy Ks y v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 hle
      linarith
    have h1 : 0 < lazyKernel K u y := by
      by_contra hle
      push Not at hle
      have : lazyKernel K u y * composeLazy Ks y v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle h2.le
      linarith
    have hry : v r = y r := ih (fun L hL => hnonneg L (by simp [hL]))
      (fun L hL => hpres L (by simp [hL])) y v h2
    have hyu : y r = u r := by
      by_cases huy : u = y
      · subst huy; rfl
      · unfold lazyKernel at h1
        simp only [huy, ↓reduceIte, mul_zero, zero_add] at h1
        have hKpos : 0 < K u y := by linarith
        exact hpres K (by simp) u y hKpos
    exact hry.trans hyu

private lemma composeLazy_prefix_bound_aux {d n : ℕ}
    (w : TreeSheet d n) :
    ∀ (m : ℕ) (idx : Fin m → Fin n) (Ks : Fin m → TreeSheet d n → TreeSheet d n → ℝ),
      (∀ i : Fin m, IsStochastic (Ks i)) →
      (∀ i : Fin m, ChangesAt (idx i) (Ks i)) →
      (∀ i j : Fin m, i.1 < j.1 → (idx i).1 < (idx j).1) →
      ∀ u : TreeSheet d n,
        (∑ v ∈ Finset.univ.filter (fun v : TreeSheet d n => ∀ i : Fin m, v (idx i) = w (idx i)),
          composeLazy (List.ofFn Ks) u v) ≤ (1 / 2 : ℝ) ^ m := by
  intro m
  induction m with
  | zero =>
    intro idx Ks _ _ _ u
    simp only [List.ofFn_zero, composeLazy, pow_zero]
    have hle :
        (∑ v ∈ Finset.univ.filter (fun v : TreeSheet d n => ∀ i : Fin 0, v (idx i) = w (idx i)),
          if u = v then (1 : ℝ) else 0) ≤
        ∑ v : TreeSheet d n, if u = v then (1 : ℝ) else 0 :=
      Finset.sum_le_univ_sum_of_nonneg (fun v => by split_ifs <;> norm_num)
    simp at hle ⊢
  | succ m ih =>
    intro idx Ks hSt hCh hInc u
    rw [List.ofFn_succ, composeLazy]
    let idx' : Fin m → Fin n := fun i => idx i.succ
    let Ks' : Fin m → TreeSheet d n → TreeSheet d n → ℝ := fun i => Ks i.succ
    have hSt' : ∀ i : Fin m, IsStochastic (Ks' i) := fun i => hSt i.succ
    have hCh' : ∀ i : Fin m, ChangesAt (idx' i) (Ks' i) := fun i => hCh i.succ
    have hInc' : ∀ i j : Fin m, i.1 < j.1 → (idx' i).1 < (idx' j).1 := by
      intro i j hij
      exact hInc i.succ j.succ (Nat.succ_lt_succ hij)
    have hpres0 : ∀ y v : TreeSheet d n,
        0 < composeLazy (List.ofFn Ks') y v → v (idx 0) = y (idx 0) := by
      apply composeLazy_preserves_coord (idx 0) (List.ofFn Ks')
      · intro L hL
        rw [List.mem_ofFn] at hL
        obtain ⟨j, rfl⟩ := hL
        exact (hSt' j).1
      · intro L hL x z hxz
        rw [List.mem_ofFn] at hL
        obtain ⟨j, rfl⟩ := hL
        have hlt : (idx 0).1 < (idx' j).1 := hInc 0 j.succ (Nat.succ_pos j.1)
        exact ((hCh' j) x z hxz).1 (idx 0) hlt
    have hrest_nonneg : ∀ y v : TreeSheet d n, 0 ≤ composeLazy (List.ofFn Ks') y v := by
      clear ih hpres0
      suffices ∀ (Ls : List (TreeSheet d n → TreeSheet d n → ℝ)),
          (∀ L ∈ Ls, IsStochastic L) → ∀ y v, 0 ≤ composeLazy Ls y v by
        apply this
        intro L hL
        rw [List.mem_ofFn] at hL
        obtain ⟨j, rfl⟩ := hL
        exact hSt' j
      intro Ls hLs
      induction Ls with
      | nil => intro y v; simp only [composeLazy]; split_ifs <;> norm_num
      | cons L Ls ih2 =>
        intro y v
        simp only [composeLazy, matMul]
        refine Finset.sum_nonneg (fun z _ => mul_nonneg ?_ (ih2 (fun M hM => hLs M (by simp [hM])) z v))
        unfold lazyKernel
        have hI : (0 : ℝ) ≤ if y = z then 1 else 0 := by split_ifs <;> norm_num
        linarith [(hLs L (by simp)).1 y z]
    have hlazy_nonneg : ∀ y : TreeSheet d n, 0 ≤ lazyKernel (Ks 0) u y := by
      intro y
      unfold lazyKernel
      have hI : (0 : ℝ) ≤ if u = y then 1 else 0 := by split_ifs <;> norm_num
      linarith [(hSt 0).1 u y]
    let S := Finset.univ.filter (fun v : TreeSheet d n => ∀ i : Fin (m + 1), v (idx i) = w (idx i))
    let S' := Finset.univ.filter (fun v : TreeSheet d n => ∀ i : Fin m, v (idx' i) = w (idx' i))
    have hSsub : S ⊆ S' := by
      intro v hv
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      intro i
      exact hv i.succ
    have hstep1 :
        (∑ v ∈ S, matMul (lazyKernel (Ks 0)) (composeLazy (List.ofFn Ks')) u v) =
        ∑ y : TreeSheet d n, lazyKernel (Ks 0) u y *
          (∑ v ∈ S, composeLazy (List.ofFn Ks') y v) := by
      unfold matMul
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun y _ => (Finset.mul_sum _ _ _).symm)
    rw [hstep1]
    have hterm_le : ∀ y : TreeSheet d n,
        lazyKernel (Ks 0) u y * (∑ v ∈ S, composeLazy (List.ofFn Ks') y v) ≤
        (if y (idx 0) = w (idx 0) then lazyKernel (Ks 0) u y else 0) * ((1 / 2 : ℝ) ^ m) := by
      intro y
      by_cases hy : y (idx 0) = w (idx 0)
      · simp only [hy, ↓reduceIte]
        refine mul_le_mul_of_nonneg_left ?_ (hlazy_nonneg y)
        calc
          (∑ v ∈ S, composeLazy (List.ofFn Ks') y v)
              ≤ ∑ v ∈ S', composeLazy (List.ofFn Ks') y v :=
                Finset.sum_le_sum_of_subset_of_nonneg hSsub (fun v _ _ => hrest_nonneg y v)
          _ ≤ (1 / 2 : ℝ) ^ m := ih idx' Ks' hSt' hCh' hInc' y
      · simp only [hy, ↓reduceIte, zero_mul]
        have hzero : (∑ v ∈ S, composeLazy (List.ofFn Ks') y v) = 0 := by
          refine Finset.sum_eq_zero (fun v hv => ?_)
          have hv0 : v (idx 0) = w (idx 0) :=
            (Finset.mem_filter.mp hv).2 0
          by_contra hne
          have hpos : 0 < composeLazy (List.ofFn Ks') y v :=
            lt_of_le_of_ne (hrest_nonneg y v) (Ne.symm hne)
          exact hy ((hpres0 y v hpos).symm.trans hv0)
        rw [hzero, mul_zero]
    have hsum_le :
        (∑ y : TreeSheet d n, lazyKernel (Ks 0) u y *
          (∑ v ∈ S, composeLazy (List.ofFn Ks') y v)) ≤
        (∑ y : TreeSheet d n, if y (idx 0) = w (idx 0) then lazyKernel (Ks 0) u y else 0) *
          ((1 / 2 : ℝ) ^ m) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun y _ => hterm_le y)
    have hhalf :
        (∑ y : TreeSheet d n, if y (idx 0) = w (idx 0) then lazyKernel (Ks 0) u y else 0) ≤
          (1 / 2 : ℝ) := by
      by_cases hu : u (idx 0) = w (idx 0)
      · have hEq :
            (∑ y : TreeSheet d n, if y (idx 0) = w (idx 0) then lazyKernel (Ks 0) u y else 0) =
            (1 / 2 : ℝ) * (∑ y : TreeSheet d n, if u = y then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          by_cases hy : y (idx 0) = w (idx 0)
          · simp only [hy, ↓reduceIte]
            unfold lazyKernel
            have hK0 : Ks 0 u y = 0 := by
              by_contra hne
              have hpos : 0 < Ks 0 u y := lt_of_le_of_ne ((hSt 0).1 u y) (Ne.symm hne)
              exact ((hCh 0) u y hpos).2 (hy.trans hu.symm)
            rw [hK0, mul_zero, add_zero]
          · simp only [hy, ↓reduceIte]
            have huy : u ≠ y := fun hEq => hy (hEq ▸ hu)
            simp [huy]
        rw [hEq]
        simp
      · have hle :
            (∑ y : TreeSheet d n, if y (idx 0) = w (idx 0) then lazyKernel (Ks 0) u y else 0) ≤
            (1 / 2 : ℝ) * (∑ y : TreeSheet d n, Ks 0 u y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun y _ => ?_)
          by_cases hy : y (idx 0) = w (idx 0)
          · simp only [hy, ↓reduceIte]
            unfold lazyKernel
            have huy : u ≠ y := fun hEq => hu (hEq ▸ hy)
            simp [huy]
          · simp only [hy, ↓reduceIte]
            linarith [(hSt 0).1 u y]
        rw [(hSt 0).2 u, mul_one] at hle
        exact hle
    calc
      (∑ y : TreeSheet d n, lazyKernel (Ks 0) u y * (∑ v ∈ S, composeLazy (List.ofFn Ks') y v))
          ≤ (∑ y : TreeSheet d n, if y (idx 0) = w (idx 0) then lazyKernel (Ks 0) u y else 0) *
              ((1 / 2 : ℝ) ^ m) := hsum_le
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hhalf (by positivity)
      _ = (1 / 2 : ℝ) ^ (m + 1) := (pow_succ' _ _).symm

private lemma treeJ_prefix_bound {d n k : ℕ} (hk : k ≤ n)
    (K : Fin k → TreeSheet d n → TreeSheet d n → ℝ)
    (hSt : ∀ i : Fin k, IsStochastic (K i))
    (hCh : ∀ i : Fin k, ChangesAt ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ (K i))
    (u : TreeSheet d n) (w : TreeSheet d k) :
    (∑ v ∈ Finset.univ.filter (fun v : TreeSheet d n => takePrefix hk v = w),
      treeJ k K u v) ≤ (1 / 2 : ℝ) ^ k := by
  by_cases hd : d = 0
  · subst hd
    by_cases hk0 : k = 0
    · subst hk0
      simp only [treeJ, List.ofFn_zero, composeLazy, pow_zero]
      have hle :
          (∑ v ∈ Finset.univ.filter (fun v : TreeSheet 0 n => takePrefix hk v = w),
            if u = v then (1 : ℝ) else 0) ≤
          ∑ v : TreeSheet 0 n, if u = v then (1 : ℝ) else 0 :=
        Finset.sum_le_univ_sum_of_nonneg (fun v => by split_ifs <;> norm_num)
      simpa using hle
    · exact Fin.elim0 (w ⟨0, Nat.pos_of_ne_zero hk0⟩)
  · let wExt : TreeSheet d n := fun j =>
      if hj : j.1 < k then w ⟨j.1, hj⟩ else ⟨0, Nat.pos_of_ne_zero hd⟩
    let idx : Fin k → Fin n := fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
    have hfilt :
        Finset.univ.filter (fun v : TreeSheet d n => takePrefix hk v = w) =
        Finset.univ.filter (fun v : TreeSheet d n => ∀ i : Fin k, v (idx i) = wExt (idx i)) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i
        have hi : (idx i).1 < k := i.2
        simp only [wExt, hi, ↓reduceDIte]
        have := congrFun h i
        simpa [takePrefix, idx] using this
      · intro h
        funext i
        have hi : (idx i).1 < k := i.2
        have h' := h i
        simp only [wExt, hi, ↓reduceDIte] at h'
        simpa [takePrefix, idx] using h'
    rw [hfilt, treeJ]
    exact composeLazy_prefix_bound_aux wExt k idx K hSt hCh (fun i j hij => hij) u

private lemma composeLazy_group_invariant {V : Type*} [Fintype V] [DecidableEq V]
    {G : Type*} [Group G] [MulAction G V]
    (Ks : List (V → V → ℝ))
    (hinv : ∀ K ∈ Ks, ∀ (g : G) (u v : V), K (g • u) (g • v) = K u v) :
    ∀ (g : G) (u v : V), composeLazy Ks (g • u) (g • v) = composeLazy Ks u v := by
  induction Ks with
  | nil =>
    intro g u v
    simp only [composeLazy]
    have hiff : (g • u = g • v) ↔ (u = v) :=
      ⟨fun h => MulAction.injective g h, fun h => h ▸ rfl⟩
    simp [hiff]
  | cons K Ks ih =>
    intro g u v
    simp only [composeLazy, matMul]
    have hK := hinv K (by simp)
    have hrest := ih (fun L hL => hinv L (by simp [hL]))
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hl : lazyKernel K (g • u) (g • y) = lazyKernel K u y := by
      unfold lazyKernel
      have hiff : (g • u = g • y) ↔ (u = y) :=
        ⟨fun h => MulAction.injective g h, fun h => h ▸ rfl⟩
      rw [hK g u y]
      simp [hiff]
    change lazyKernel K (g • u) (g • y) * composeLazy Ks (g • y) (g • v) =
      lazyKernel K u y * composeLazy Ks y v
    rw [hl, hrest g y v]

private lemma projGStep_surj (MT : MonodromyTower) (k : ℕ) :
    ∀ m : ℕ, Function.Surjective (MT.projGStep k m) := by
  intro m
  induction m with
  | zero => exact Function.surjective_id
  | succ m ih => exact ih.comp (MT.projG_surj (k + m))

private lemma projTStep_surj (MT : MonodromyTower) (k : ℕ) :
    ∀ m : ℕ, Function.Surjective (MT.projTStep k m) := by
  intro m
  induction m with
  | zero => exact Function.surjective_id
  | succ m ih => exact ih.comp (MT.projT_surj (k + m))

private lemma projTStep_equivariant (MT : MonodromyTower) (k : ℕ) :
    ∀ (m : ℕ) (g : MT.G (k + m)) (x : MT.T (k + m)),
      MT.projTStep k m (g • x) = MT.projGStep k m g • MT.projTStep k m x := by
  intro m
  induction m with
  | zero => intro g x; rfl
  | succ m ih =>
    intro g x
    simp only [MonodromyTower.projTStep, MonodromyTower.projGStep, MonoidHom.coe_comp,
      Function.comp_apply]
    rw [MT.equivariant, ih]

private lemma eq_rec_symm_cancel {α : Type*} {P : α → Type*} {a b : α}
    (h : a = b) (x : P a) : h.symm ▸ (h ▸ x) = x := by
  subst h; rfl

private lemma eq_rec_smul {α : Type*} {G T : α → Type*}
    [∀ a, Group (G a)] [∀ a, MulAction (G a) (T a)] {a b : α}
    (h : a = b) (g : G a) (x : T a) :
    (h ▸ (g • x) : T b) = (h ▸ g : G b) • (h ▸ x : T b) := by
  subst h; rfl

private lemma eq_rec_inv {α : Type*} {G : α → Type*}
    [∀ a, Group (G a)] {a b : α} (h : a = b) (g : G a) :
    (h ▸ (g⁻¹) : G b) = (h ▸ g : G b)⁻¹ := by
  subst h; rfl

private lemma projGStep_comp_add (MT : MonodromyTower) (k L : ℕ) :
    ∀ (n : ℕ) (g : MT.G ((k + L) + n)),
      MT.projGStep k L (MT.projGStep (k + L) n g) =
        MT.projGStep k (L + n) ((Nat.add_assoc k L n).symm ▸ g) := by
  intro n
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    have hcast :
        ∀ (a b : ℕ) (h : a = b) (x : MT.G (a + 1)),
          MT.projG b (congrArg (· + 1) h ▸ x) = h ▸ MT.projG a x := by
      intro a b h x; subst h; rfl
    change MT.projGStep k L (MT.projGStep (k + L) n (MT.projG ((k + L) + n) g)) =
      MT.projGStep k (L + n) (MT.projG (k + (L + n)) ((Nat.add_assoc k L (n + 1)).symm ▸ g))
    rw [ih (MT.projG ((k + L) + n) g)]
    congr 1
    exact (hcast ((k + L) + n) (k + (L + n)) (Nat.add_assoc k L n) g).symm

private lemma projTStep_comp_add (MT : MonodromyTower) (k L : ℕ) :
    ∀ (n : ℕ) (x : MT.T ((k + L) + n)),
      MT.projTStep k L (MT.projTStep (k + L) n x) =
        MT.projTStep k (L + n) ((Nat.add_assoc k L n).symm ▸ x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    have hcast :
        ∀ (a b : ℕ) (h : a = b) (z : MT.T (a + 1)),
          MT.projT b (congrArg (· + 1) h ▸ z) = h ▸ MT.projT a z := by
      intro a b h z; subst h; rfl
    change MT.projTStep k L (MT.projTStep (k + L) n (MT.projT ((k + L) + n) x)) =
      MT.projTStep k (L + n) (MT.projT (k + (L + n)) ((Nat.add_assoc k L (n + 1)).symm ▸ x))
    rw [ih (MT.projT ((k + L) + n) x)]
    congr 1
    exact (hcast ((k + L) + n) (k + (L + n)) (Nat.add_assoc k L n) x).symm

private lemma kernel_orbit_card_le (MT : MonodromyTower) (k m : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k m) (MT.T (k + m))) ≤
      Fintype.card (MT.G k) := by
  obtain ⟨x₀⟩ := MT.instNonemptyT (k + m)
  let lift : MT.G k → MT.G (k + m) := fun h => Classical.choose (projGStep_surj MT k m h)
  have hlift : ∀ h, MT.projGStep k m (lift h) = h :=
    fun h => Classical.choose_spec (projGStep_surj MT k m h)
  let φ : MT.G k → MulAction.orbitRel.Quotient (MT.kernelSubgroup k m) (MT.T (k + m)) :=
    fun h => Quotient.mk _ (lift h • x₀)
  have hsurj : Function.Surjective φ := by
    intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g₁, hg₁⟩ := MT.transitive (k + m) x₀ y
    let h := MT.projGStep k m g₁
    refine ⟨h, ?_⟩
    apply Quotient.sound
    have hmem : (lift h) * g₁⁻¹ ∈ MT.kernelSubgroup k m := by
      change MT.projGStep k m ((lift h) * g₁⁻¹) = 1
      rw [map_mul, map_inv, hlift h]
      exact mul_inv_cancel h
    refine ⟨⟨(lift h) * g₁⁻¹, hmem⟩, ?_⟩
    change ((lift h) * g₁⁻¹) • y = lift h • x₀
    rw [← hg₁, mul_smul, inv_smul_smul]
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_surjective φ hsurj

private lemma kernel_orbit_card_mono (MT : MonodromyTower) (k m : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k m) (MT.T (k + m))) ≤
      Nat.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k (m + 1)) (MT.T (k + (m + 1)))) := by
  let ψ : MulAction.orbitRel.Quotient (MT.kernelSubgroup k (m + 1)) (MT.T (k + (m + 1))) →
      MulAction.orbitRel.Quotient (MT.kernelSubgroup k m) (MT.T (k + m)) :=
    Quotient.lift (fun x => Quotient.mk _ (MT.projT (k + m) x)) (by
      intro x y hxy
      obtain ⟨⟨g, hg⟩, rfl⟩ := hxy
      apply Quotient.sound
      have hg' : MT.projG (k + m) g ∈ MT.kernelSubgroup k m := hg
      refine ⟨⟨MT.projG (k + m) g, hg'⟩, ?_⟩
      change MT.projG (k + m) g • MT.projT (k + m) y = MT.projT (k + m) (g • y)
      exact (MT.equivariant (k + m) g y).symm)
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    obtain ⟨x, hx⟩ := MT.projT_surj (k + m) y
    exact ⟨Quotient.mk _ x, by change Quotient.mk _ (MT.projT (k + m) x) = _; rw [hx]⟩
  exact Nat.card_le_card_of_surjective ψ hsurj

private lemma exists_stabilization_nat (f : ℕ → ℕ) (B : ℕ)
    (hmono : ∀ m, f m ≤ f (m + 1)) (hbd : ∀ m, f m ≤ B) :
    ∃ L : ℕ, ∀ n : ℕ, f (L + n) = f L := by
  have hle : ∀ a b, a ≤ b → f a ≤ f b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih => exact (ih (Nat.le_add_right a d)).trans (hmono (a + d))
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  have hbdd : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨m, rfl⟩; exact hbd m⟩
  let M := sSup (Set.range f)
  have hM_mem : M ∈ Set.range f := Nat.sSup_mem hne hbdd
  obtain ⟨L, hL⟩ := hM_mem
  refine ⟨L, fun n => ?_⟩
  have h1 : f L ≤ f (L + n) := hle L (L + n) (Nat.le_add_right L n)
  have h2 : f (L + n) ≤ M := le_csSup hbdd ⟨L + n, rfl⟩
  omega

private lemma monodromy_kernel_stabilization (MT : MonodromyTower) (k : ℕ) :
    (∀ m : ℕ,
      Nat.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k m) (MT.T (k + m))) ≤
        Fintype.card (MT.G k)) ∧
    (∃ L : ℕ, ∀ (n : ℕ) (x y : MT.T ((k + L) + n)),
      MT.projTStep (k + L) n x = MT.projTStep (k + L) n y →
      (∃ g : MT.G ((k + L) + n),
        MT.projGStep k L (MT.projGStep (k + L) n g) = 1 ∧ g • x = y) ∧
      (∀ (F : MT.T ((k + L) + n) → MT.T k → ℝ),
        (∀ (g : MT.G ((k + L) + n)) (u : MT.T ((k + L) + n)) (w : MT.T k),
          F (g • u) (MT.projGStep k L (MT.projGStep (k + L) n g) • w) = F u w) →
        ∀ w : MT.T k, F x w = F y w)) := by
  refine ⟨kernel_orbit_card_le MT k, ?_⟩
  let c : ℕ → ℕ := fun m =>
    Nat.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k m) (MT.T (k + m)))
  obtain ⟨L, hL⟩ := exists_stabilization_nat c (Fintype.card (MT.G k))
    (kernel_orbit_card_mono MT k) (kernel_orbit_card_le MT k)
  refine ⟨L, fun n x y hxy => ?_⟩
  have hstep_ker : ∃ g : MT.G ((k + L) + n),
      MT.projGStep k L (MT.projGStep (k + L) n g) = 1 ∧ g • x = y := by
    let x' : MT.T (k + (L + n)) := (Nat.add_assoc k L n).symm ▸ x
    let y' : MT.T (k + (L + n)) := (Nat.add_assoc k L n).symm ▸ y
    let Ψ : MulAction.orbitRel.Quotient (MT.kernelSubgroup k (L + n)) (MT.T (k + (L + n))) →
        MulAction.orbitRel.Quotient (MT.kernelSubgroup k L) (MT.T (k + L)) :=
      Quotient.lift
        (fun z => Quotient.mk _ (MT.projTStep (k + L) n ((Nat.add_assoc k L n) ▸ z)))
        (by
          intro z₁ z₂ hz
          obtain ⟨⟨g, hg⟩, rfl⟩ := hz
          apply Quotient.sound
          let g0 : MT.G ((k + L) + n) := (Nat.add_assoc k L n) ▸ g
          have hmem : MT.projGStep (k + L) n g0 ∈ MT.kernelSubgroup k L := by
            change MT.projGStep k L (MT.projGStep (k + L) n g0) = 1
            rw [projGStep_comp_add MT k L n g0]
            have hcancel : (Nat.add_assoc k L n).symm ▸ g0 = g :=
              eq_rec_symm_cancel (P := MT.G) (Nat.add_assoc k L n).symm g
            rw [hcancel]
            exact hg
          refine ⟨⟨MT.projGStep (k + L) n g0, hmem⟩, ?_⟩
          have hsmul :
              ((Nat.add_assoc k L n) ▸ (g • z₂) : MT.T ((k + L) + n)) =
                g0 • ((Nat.add_assoc k L n) ▸ z₂ : MT.T ((k + L) + n)) :=
            eq_rec_smul (G := MT.G) (T := MT.T) (Nat.add_assoc k L n).symm g z₂
          change MT.projGStep (k + L) n g0 •
              MT.projTStep (k + L) n ((Nat.add_assoc k L n) ▸ z₂) =
            MT.projTStep (k + L) n ((Nat.add_assoc k L n) ▸ (g • z₂))
          rw [hsmul, projTStep_equivariant])
    have hΨ_surj : Function.Surjective Ψ := by
      intro q
      obtain ⟨w, rfl⟩ := Quotient.exists_rep q
      obtain ⟨z0, hz0⟩ := projTStep_surj MT (k + L) n w
      refine ⟨Quotient.mk _ ((Nat.add_assoc k L n).symm ▸ z0), ?_⟩
      change Quotient.mk _ (MT.projTStep (k + L) n
        ((Nat.add_assoc k L n) ▸ ((Nat.add_assoc k L n).symm ▸ z0))) = _
      have hcancel :
          ((Nat.add_assoc k L n) ▸ ((Nat.add_assoc k L n).symm ▸ z0) : MT.T ((k + L) + n)) = z0 :=
        eq_rec_symm_cancel (P := MT.T) (Nat.add_assoc k L n) z0
      rw [hcancel, hz0]
    have hΨ_bij : Function.Bijective Ψ := by
      classical
      have : Finite (MulAction.orbitRel.Quotient (MT.kernelSubgroup k (L + n))
          (MT.T (k + (L + n)))) := Quotient.finite _
      have : Finite (MulAction.orbitRel.Quotient (MT.kernelSubgroup k L)
          (MT.T (k + L))) := Quotient.finite _
      let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (MT.kernelSubgroup k (L + n))
          (MT.T (k + (L + n))))
      let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient (MT.kernelSubgroup k L)
          (MT.T (k + L)))
      have hcardEq : Fintype.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k (L + n))
          (MT.T (k + (L + n)))) =
        Fintype.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k L) (MT.T (k + L))) := by
        have hLn := hL n
        dsimp only [c] at hLn
        simpa [Nat.card_eq_fintype_card] using hLn
      exact (Fintype.bijective_iff_surjective_and_card Ψ).mpr ⟨hΨ_surj, hcardEq⟩
    have hΨ_eq : Ψ (Quotient.mk _ x') = Ψ (Quotient.mk _ y') := by
      change Quotient.mk _ (MT.projTStep (k + L) n ((Nat.add_assoc k L n) ▸ x')) =
        Quotient.mk _ (MT.projTStep (k + L) n ((Nat.add_assoc k L n) ▸ y'))
      have hx' : ((Nat.add_assoc k L n) ▸ x' : MT.T ((k + L) + n)) = x :=
        eq_rec_symm_cancel (P := MT.T) (Nat.add_assoc k L n) x
      have hy' : ((Nat.add_assoc k L n) ▸ y' : MT.T ((k + L) + n)) = y :=
        eq_rec_symm_cancel (P := MT.T) (Nat.add_assoc k L n) y
      rw [hx', hy', hxy]
    have hq_eq : (Quotient.mk _ x' :
        MulAction.orbitRel.Quotient (MT.kernelSubgroup k (L + n)) (MT.T (k + (L + n)))) =
        Quotient.mk _ y' := hΨ_bij.1 hΨ_eq
    have hrel : (MulAction.orbitRel (MT.kernelSubgroup k (L + n)) (MT.T (k + (L + n)))) x' y' :=
      Quotient.exact hq_eq
    obtain ⟨⟨g', hg'⟩, hgy⟩ := hrel
    let g : MT.G ((k + L) + n) := ((Nat.add_assoc k L n) ▸ g')⁻¹
    refine ⟨g, ?_, ?_⟩
    · rw [projGStep_comp_add MT k L n g]
      have hcast_inv :
          ((Nat.add_assoc k L n).symm ▸ g : MT.G (k + (L + n))) = g'⁻¹ := by
        dsimp [g]
        rw [eq_rec_inv (G := MT.G) (Nat.add_assoc k L n),
            eq_rec_symm_cancel (P := MT.G) (Nat.add_assoc k L n).symm g']
      rw [hcast_inv, map_inv]
      change (MT.projGStep k (L + n) g')⁻¹ = 1
      rw [show MT.projGStep k (L + n) g' = 1 from hg', inv_one]
    · have hsmul : ((Nat.add_assoc k L n) ▸ g' : MT.G ((k + L) + n)) • y = x := by
        have hgy' : g' • y' = x' := hgy
        have htr : ((Nat.add_assoc k L n) ▸ (g' • y') : MT.T ((k + L) + n)) =
            ((Nat.add_assoc k L n) ▸ g' : MT.G ((k + L) + n)) •
              ((Nat.add_assoc k L n) ▸ y' : MT.T ((k + L) + n)) :=
          eq_rec_smul (G := MT.G) (T := MT.T) (Nat.add_assoc k L n).symm g' y'
        have hx' : ((Nat.add_assoc k L n) ▸ x' : MT.T ((k + L) + n)) = x :=
          eq_rec_symm_cancel (P := MT.T) (Nat.add_assoc k L n) x
        have hy' : ((Nat.add_assoc k L n) ▸ y' : MT.T ((k + L) + n)) = y :=
          eq_rec_symm_cancel (P := MT.T) (Nat.add_assoc k L n) y
        rw [← hx', ← hgy', htr, hy']
      dsimp [g]
      rw [← hsmul, inv_smul_smul]
  refine ⟨hstep_ker, fun F hF w => ?_⟩
  obtain ⟨g, hg1, hgx⟩ := hstep_ker
  have h1 := hF g x w
  rw [hgx, hg1, one_smul] at h1
  exact h1.symm

/-- Complete unconditional proof of Section 3. -/
theorem proof_sec_3_tree_transitions_prefix_bound_and_kernel_stabilization :
    (∀ (d n k : ℕ) (hk : k ≤ n)
      (K : Fin k → TreeSheet d n → TreeSheet d n → ℝ),
      (∀ i : Fin k, IsDoublyStochastic (K i)) →
      (∀ i : Fin k, ChangesAt ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ (K i)) →
      IsDoublyStochastic (treeJ k K) ∧
      (∀ (u : TreeSheet d n) (w : TreeSheet d k),
        (∑ v ∈ Finset.univ.filter (fun v : TreeSheet d n => takePrefix hk v = w),
          treeJ k K u v) ≤ (1 / 2 : ℝ) ^ k) ∧
      (∀ (φ : TreeSheet d n → ℝ),
        expectedDiscrepancy (treeJ k K) φ ≤
          ∑ i : Fin k, expectedDiscrepancy (K i) φ)) ∧
    (∀ (d n k : ℕ) (G : Type) [Group G] [MulAction G (TreeSheet d n)]
      (K : Fin k → TreeSheet d n → TreeSheet d n → ℝ),
      (∀ (i : Fin k) (g : G) (u v : TreeSheet d n), K i (g • u) (g • v) = K i u v) →
      ∀ (g : G) (u v : TreeSheet d n),
        treeJ k K (g • u) (g • v) = treeJ k K u v) ∧
    (∀ (MT : MonodromyTower) (k : ℕ),
      (∀ m : ℕ,
        Nat.card (MulAction.orbitRel.Quotient (MT.kernelSubgroup k m) (MT.T (k + m))) ≤
          Fintype.card (MT.G k)) ∧
      (∃ L : ℕ, ∀ (n : ℕ) (x y : MT.T ((k + L) + n)),
        MT.projTStep (k + L) n x = MT.projTStep (k + L) n y →
        (∃ g : MT.G ((k + L) + n),
          MT.projGStep k L (MT.projGStep (k + L) n g) = 1 ∧ g • x = y) ∧
        (∀ (F : MT.T ((k + L) + n) → MT.T k → ℝ),
          (∀ (g : MT.G ((k + L) + n)) (u : MT.T ((k + L) + n)) (w : MT.T k),
            F (g • u) (MT.projGStep k L (MT.projGStep (k + L) n g) • w) = F u w) →
          ∀ w : MT.T k, F x w = F y w))) := by
  refine ⟨?_, ?_, monodromy_kernel_stabilization⟩
  · intro d n k hk K hDS hCh
    have hDS_list : ∀ L ∈ List.ofFn K, IsDoublyStochastic L := by
      intro L hL
      rw [List.mem_ofFn] at hL
      obtain ⟨i, rfl⟩ := hL
      exact hDS i
    refine ⟨isDoublyStochastic_composeLazy _ hDS_list,
      treeJ_prefix_bound hk K (fun i => (hDS i).1) hCh, fun φ => ?_⟩
    have hle := expectedDiscrepancy_composeLazy_le (List.ofFn K) hDS_list φ
    have hsum : ((List.ofFn K).map (fun L => expectedDiscrepancy L φ)).sum =
        ∑ i : Fin k, expectedDiscrepancy (K i) φ := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    exact hle.trans_eq hsum
  · intro d n k G _ _ K hinv g u v
    apply composeLazy_group_invariant (List.ofFn K)
    intro L hL
    rw [List.mem_ofFn] at hL
    obtain ⟨i, rfl⟩ := hL
    exact hinv i

end CurveDML
