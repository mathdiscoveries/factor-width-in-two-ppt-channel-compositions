/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Tactic.Positivity

/-! # A large multiple of a positive semidefinite form

The compactness step of Lemma 2.5 of the written proof: let `F` and `G` be continuous functions
on `ι → ℝ` (`ι` finite) with `F (c • x) = c² F x` and `G (c • x) = c² G x`, `G ≥ 0`, and
`F x > 0` whenever `x ≠ 0` and `G x = 0`. Then some natural `N` has `F x + N G x > 0` for all
`x ≠ 0`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift

/-- The compactness step in the proof of Lemma 2.5 of the written proof. -/
theorem exists_nat_add_pos {ι : Type*} [Fintype ι] (F G : (ι → ℝ) → ℝ) (hF : Continuous F)
    (hG : Continuous G) (hFs : ∀ (c : ℝ) x, F (c • x) = c ^ 2 * F x)
    (hGs : ∀ (c : ℝ) x, G (c • x) = c ^ 2 * G x) (hG0 : ∀ x, 0 ≤ G x)
    (hker : ∀ x, x ≠ 0 → G x = 0 → 0 < F x) :
    ∃ N : ℕ, ∀ x, x ≠ 0 → 0 < F x + N * G x := by
  by_contra hcon
  push Not at hcon
  set K : ℕ → Set (ι → ℝ) := fun N => Metric.sphere 0 1 ∩ {x | F x + N * G x ≤ 0} with hK
  have hcl : ∀ N, IsClosed (K N) := fun N =>
    Metric.isClosed_sphere.inter (isClosed_le (hF.add (continuous_const.mul hG)) continuous_const)
  have hdec : ∀ N, K (N + 1) ⊆ K N := by
    rintro N x ⟨hx1, hx2⟩
    refine ⟨hx1, ?_⟩
    simp only [Set.mem_ofPred_eq, Nat.cast_succ] at hx2 ⊢
    nlinarith [hG0 x]
  have hne : ∀ N, (K N).Nonempty := by
    intro N
    obtain ⟨x, hx0, hx⟩ := hcon N
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    refine ⟨‖x‖⁻¹ • x, ?_, ?_⟩
    · simp [norm_smul, hn]
    · simp only [Set.mem_ofPred_eq, hFs, hGs]
      have : (0 : ℝ) ≤ (‖x‖⁻¹) ^ 2 := by positivity
      nlinarith
  have hc0 : IsCompact (K 0) := (isCompact_sphere 0 1).of_isClosed_subset (hcl 0)
    Set.inter_subset_left
  obtain ⟨y, hy⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hdec hne hc0 hcl
  simp only [Set.mem_iInter] at hy
  have hy0 : y ≠ 0 := by
    intro h0
    have := (hy 0).1
    simp [h0] at this
  have hyN : ∀ N : ℕ, F y + N * G y ≤ 0 := fun N => (hy N).2
  rcases (hG0 y).eq_or_lt with hGy | hGy
  · have := hker y hy0 hGy.symm
    have := hyN 0
    simp at this
    linarith
  · obtain ⟨N, hN⟩ := exists_nat_gt (-F y / G y)
    have h1 := hyN N
    rw [div_lt_iff₀ hGy] at hN
    linarith

end Lift
end FactorWidthTwoPptChannelCompositions
