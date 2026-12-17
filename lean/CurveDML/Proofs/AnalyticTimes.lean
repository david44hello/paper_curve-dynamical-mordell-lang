-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import CurveDML.Defs.Core
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring

/-! # Arithmetic progressions from local p-adic interpolation

Compactness gives a common refinement of the original residue classes.
On each refined class all values vanish or at most one value vanishes.
This works for local analytic interpolation, without a global identity
principle on a disconnected space.
-/

namespace CurveDML

open Filter Metric Topology

private theorem by_residue_classes (S : Set ℕ) (q : ℕ) (hq : 0 < q)
    (hr : ∀ b : ℕ, (∀ k : ℕ, b + k*q ∈ S) ∨
      {k : ℕ | b + k*q ∈ S}.Subsingleton) :
    IsFiniteUnionArithProgAndFinite S := by
  classical
  let full (b : ℕ) := ∀ k : ℕ, b + k*q ∈ S
  let I := (Finset.range q).filter full
  let rest := S \ ⋃ b ∈ I, ArithProg b q
  have hf : rest.Finite := by
    let T (b : ℕ) := {k : ℕ | b + k*q ∈ S ∧ ¬full b}
    have ht (b : ℕ) : (T b).Subsingleton := by
      rintro k ⟨hk,hb⟩ l ⟨hl,_⟩
      exact (hr b).resolve_left hb hk hl
    apply ((Set.finite_Iio q).biUnion (t := fun b => (fun k => b + k*q) '' T b)
      (fun b _ => ((ht b).image _).finite)).subset
    rintro n ⟨hn,hn'⟩
    have hd : n%q + n/q*q = n := by rw [Nat.mul_comm]; exact Nat.mod_add_div _ _
    have hb : ¬full (n%q) := by
      intro h
      apply hn'
      exact Set.mem_iUnion₂.mpr ⟨n%q,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt n hq),h⟩,n/q,hd.symm⟩
    exact Set.mem_iUnion₂.mpr ⟨n%q,Nat.mod_lt n hq,n/q,⟨hd.symm ▸ hn,hb⟩,hd⟩
  obtain ⟨F,hF⟩ := hf.exists_finset_coe
  refine ⟨F,I,id,fun _ => q,fun _ _ => hq,?_⟩
  rw [hF]
  ext n
  constructor
  · intro hn
    by_cases hm : n ∈ ⋃ b ∈ I, ArithProg b q
    · exact Or.inr hm
    exact Or.inl ⟨hn,hm⟩
  · rintro (hn|hn)
    · exact hn.1
    obtain ⟨b,hb,k,rfl⟩ := Set.mem_iUnion₂.mp hn
    exact (Finset.mem_filter.mp hb).2 k

variable {p : ℕ} [Fact p.Prime] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E]

private theorem analytic_residues (F : ℚ_[p] → E)
    (ha : AnalyticOnNhd ℚ_[p] F (closedBall 0 1)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℕ,
      (∀ k : ℕ, F ((a + k*p^n : ℕ) : ℚ_[p]) = 0) ∨
      {k : ℕ | F ((a + k*p^n : ℕ) : ℚ_[p]) = 0}.Subsingleton := by
  classical
  have near (x : closedBall (0 : ℚ_[p]) 1) :
      ∃ U : Set ℚ_[p], IsOpen U ∧ x.val ∈ U ∧
        ((∀ y ∈ U, F y = 0) ∨ ∀ y ∈ U, F y = 0 → y = x.val) := by
    rcases (ha _ x.property).eventually_eq_zero_or_eventually_ne_zero with hall|hiso
    · obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp hall
      exact ⟨ball x.val ε,isOpen_ball,mem_ball_self hε,Or.inl fun _ hy => hh hy⟩
    · obtain ⟨ε,hε,hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
      refine ⟨ball x.val ε,isOpen_ball,mem_ball_self hε, Or.inr ?_⟩
      intro y hy hz
      exact Classical.byContradiction (fun hne => hh hy hne hz)
  choose U hopen hin hzero using near
  have cover : closedBall (0 : ℚ_[p]) 1 ⊆ ⋃ x, U x :=
    fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩, hin ⟨x,hx⟩⟩
  obtain ⟨δ,hδ,hd⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall _ _) hopen cover
  have hp : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hδ hp
  refine ⟨N, ?_⟩
  intro n hn a
  have hnat (m : ℕ) : ‖(m : ℚ_[p])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one (p := p) (m : ℤ)
  obtain ⟨x,hx⟩ := hd (a : ℚ_[p]) (by rw [mem_closedBall,dist_zero_right]; exact hnat _)
  have hs (k : ℕ) : ((a + k*p^n : ℕ) : ℚ_[p]) ∈ U x := by
    apply hx
    rw [mem_ball,dist_eq_norm,Nat.cast_add,add_sub_cancel_left,Nat.cast_mul,
      Nat.cast_pow,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hnat k)).trans_lt
      ((pow_le_pow_of_le_one (norm_nonneg _) hp.le hn).trans_lt hN)
  rcases hzero x with hf|hf
  · exact Or.inl fun k => hf _ (hs k)
  · right
    intro k hk l hl
    have he := (hf _ (hs k) hk).trans (hf _ (hs l) hl).symm
    have hpn : 0 < p^n := pow_pos (Fact.out : p.Prime).pos _
    exact Nat.eq_of_mul_eq_mul_right hpn (Nat.add_left_cancel (Nat.cast_injective he))

/-- If each initial residue class has a vector-valued analytic zero test
on the p-adic integers, the simultaneous hits form finitely many positive-step
progressions and a finite exceptional set. -/
public theorem arithmetic_of_analytic_interpolation (S : Set ℕ) (q : ℕ) (hq : 0 < q)
    (F : Fin q → ℚ_[p] → E)
    (ha : ∀ b, AnalyticOnNhd ℚ_[p] (F b) (closedBall 0 1))
    (he : ∀ (b : Fin q) (j : ℕ), b.val + q*j ∈ S ↔ F b (j : ℚ_[p]) = 0) :
    IsFiniteUnionArithProgAndFinite S := by
  classical
  choose N hN using fun b => analytic_residues (F b) (ha b)
  let n := Finset.univ.sup N
  apply by_residue_classes S (q * p^n) (Nat.mul_pos hq (pow_pos (Fact.out : p.Prime).pos _))
  intro a
  let b : Fin q := ⟨a%q, Nat.mod_lt _ hq⟩
  have h (k : ℕ) : a + k*(q*p^n) ∈ S ↔ F b ((a/q + k*p^n : ℕ) : ℚ_[p]) = 0 := by
    rw [← he, Nat.mul_add, ← Nat.add_assoc, show b.val + q*(a/q) = a from Nat.mod_add_div _ _,
      Nat.mul_left_comm k q]
  rcases hN b n (Finset.le_sup (Finset.mem_univ _)) (a/q) with hall|hsub
  · exact Or.inl fun k => (h k).mpr (hall k)
  exact Or.inr fun k hk l hl => hsub ((h k).mp hk) ((h l).mp hl)

end CurveDML
