/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Lift.Coherence
public import Mathlib.Tactic.LinearCombination

/-! # The trace of `H̃ V_δ`

Section 2.8 of the written proof, for the lift of `Lift/Graph.lean` and the matrix
`E = coh ℝ b w σ` of `Lift/Coherence.lean`. Let `θ` be real and `H` a real matrix on `Fin n₀` with unit
diagonal and `H (src e) (tgt e) = H (tgt e) (src e) = -θ` for every edge `e`, put
`H̃ x y = H (fib x) (fib y)`, let `b v > 0`, `w e > 0` and `σ > 0`, and let `δ` be real. With `V_δ`
the matrix with diagonal entries the column sums `∑ z, |E z x|` and off-diagonal entries
`2 (1 - δ) E y x`, we prove
`∑ x, ∑ y, H̃ x y (V_δ) y x = ∑ v, b v - 2 (2 θ - 1) ∑ e, w e - δ Q`, where `Q` is the sum over
`x ≠ y` of `2 H̃ x y E y x` (`trace_eq`). Along the way: sums over the weak pairs, the sum of the
root weights, and `H̃ = -θ` at the weak pairs. The written proof has `θ = 4/5`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift
namespace Pt

universe u

variable {n₀ h : ℕ} {Ed : Type u} [Fintype Ed] (src tgt : Ed → Fin n₀)

open Classical

/-- Sums over the weak pairs, used in Lemma 2.5 and Section 2.8 of the written proof. -/
theorem sum_weak {M : Type*} [AddCommMonoid M] (g : Pt n₀ h Ed → Pt n₀ h Ed → M) :
    ∑ x, ∑ y, (if Weak x y then g x y else 0) =
      ∑ e, (g (.a e h le_rfl) (.f e) + g (.f e) (.a e h le_rfl)) := by
  have hrow_a : ∀ e i (hi : i ≤ h), ∑ y, (if Weak (.a e i hi) y then g (.a e i hi) y else 0) =
      if i = h then g (.a e i hi) (.f e) else 0 := by
    intro e i hi
    rw [Fintype.sum_eq_single (.f e)]
    · simp [Weak]
    · intro y hy
      rw [ite_eq_right_iff]
      intro hw
      exfalso
      cases y <;> simp only [Weak] at hw
      obtain ⟨rfl, -⟩ := hw
      exact hy rfl
  have hrow_f : ∀ e, ∑ y, (if Weak (.f e) y then g (.f e) y else 0) =
      g (.f e) (.a e h le_rfl) := by
    intro e
    rw [Fintype.sum_eq_single (.a e h le_rfl)]
    · simp [Weak]
    · intro y hy
      rw [ite_eq_right_iff]
      intro hw
      exfalso
      cases y <;> simp only [Weak] at hw
      obtain ⟨rfl, rfl⟩ := hw
      exact hy rfl
  rw [sum_eq]
  simp only [hrow_a, hrow_f]
  have h0 : ∀ x : Pt n₀ h Ed, (∀ y, ¬ Weak x y) → ∑ y, (if Weak x y then g x y else 0) = 0 :=
    fun x hx => Finset.sum_eq_zero fun y _ => ite_eq_right_iff.mpr fun hw => absurd hw (hx y)
  rw [Finset.sum_eq_zero fun v _ => h0 (.root v) fun y => by cases y <;> simp [Weak]]
  rw [Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i _ =>
    h0 _ fun y => by cases y <;> simp [Weak]]
  rw [Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun i _ =>
    h0 _ fun y => by cases y <;> simp [Weak]]
  have hlast : ∀ e, ∑ i : Fin (h + 1), (if (i : ℕ) = h then
      g (.a e i (by omega)) (.f e) else 0) = g (.a e h le_rfl) (.f e) := by
    intro e
    rw [Fintype.sum_eq_single (Fin.last h)]
    · simp
    · intro i hi
      rw [ite_eq_right_iff]
      intro hih
      exact absurd (Fin.ext (by simpa using hih)) hi
  simp only [hlast, zero_add, Finset.sum_add_distrib]

/-- The sum of the root weights, used in Section 2.8 of the written proof. -/
theorem sum_root (b : Fin n₀ → ℝ) : ∑ x : Pt n₀ h Ed, rootWt b x = ∑ v, b v := by
  rw [sum_eq]
  simp [rootWt]

omit [Fintype Ed] in
/-- `H̃ = -θ` at the weak pairs (Section 2.8). -/
theorem weak_H {θ : ℝ} (H : Matrix (Fin n₀) (Fin n₀) ℝ) (hHe : ∀ e, H (src e) (tgt e) = -θ)
    (hHe' : ∀ e, H (tgt e) (src e) = -θ) {x y : Pt n₀ h Ed} (hw : Weak x y) :
    H (fib src tgt x) (fib src tgt y) = -θ := by
  cases x <;> cases y <;> simp only [Weak] at hw
  · obtain ⟨rfl, -⟩ := hw; exact hHe _
  · obtain ⟨rfl, -⟩ := hw; exact hHe' _

/-- One pair of points in the count `Σ_u col_u + Σ_{u≠v} H̃_uv · 2E_uv` of Section 2.8 of the
written proof. -/
theorem abs_add_H {θ : ℝ} (H : Matrix (Fin n₀) (Fin n₀) ℝ) (hH1 : ∀ v, H v v = 1)
    (hHe : ∀ e, H (src e) (tgt e) = -θ) (hHe' : ∀ e, H (tgt e) (src e) = -θ)
    {b : Fin n₀ → ℝ} {w : Ed → ℝ} (hb : ∀ v, 0 < b v) (hwt : ∀ e, 0 < w e)
    {σ : ℝ} (hσ : 0 < σ) (x y : Pt n₀ h Ed) :
    |coh src tgt ℝ b w σ y x| +
      (if y = x then 0 else 2 * H (fib src tgt x) (fib src tgt y) * coh src tgt ℝ b w σ y x) =
    (if y = x then rootWt b x + σ * (sdeg src tgt x : ℝ) else 0) -
      (if Strong src tgt x y then σ else 0) -
        (if Weak x y then (2 * θ - 1) * weakWt w x else 0) := by
  by_cases hyx : y = x
  · subst hyx
    rw [abs_of_pos (coh_self_pos src tgt b w hb hσ y), coh_self]
    simp [not_weak_self, not_strong_self]
  · rw [coh_ne src tgt b w σ hyx]
    simp only [hyx, ite_false, zero_sub]
    by_cases hs : Strong src tgt x y
    · have hs' := strong_symm src tgt hs
      have hw : ¬ Weak x y := hs.2
      have hw' : ¬ Weak y x := hs'.2
      rw [fib_eq_of_strong src tgt hs, hH1]
      simp only [hs, hs', hw, hw', ite_true, ite_false]
      rw [abs_of_nonpos (by linarith)]
      ring
    · by_cases hw : Weak x y
      · have hw' := weak_symm hw
        have hs' : ¬ Strong src tgt y x := fun h' => h'.2 hw'
        rw [weak_H src tgt H hHe hHe' hw]
        have h1 : 0 < weakWt w y := by
          cases x <;> cases y <;> simp only [Weak] at hw <;> exact hwt _
        simp only [hs, hs', hw, hw', ite_true, ite_false, sub_zero]
        rw [abs_of_pos h1, weakWt_eq w hw]
        ring
      · have hw' : ¬ Weak y x := fun h' => hw (weak_symm h')
        have hs' : ¬ Strong src tgt y x := fun h' => hs (strong_symm src tgt h')
        simp [hs, hs', hw, hw']

/-- The trace identity `Tr(H̃ V_δ) = ∑ v, b v - 2 (2 θ - 1) ∑ e, w e - δ Q` for positive weights,
`σ > 0` and any `H` with unit diagonal and the value `-θ` on the edges, where `Q` is the sum over
`x ≠ y` of `2 H̃ x y E y x`. For the seed of the written proof (`b v = 1`, `w e = 1/9`, `θ = 4/5`
and `9 n₀` edges) it specializes to the formula `-n₀/5 + δ(4σN_s + 16n₀/5)` of Section 2.8 there. -/
theorem trace_eq {θ : ℝ} (H : Matrix (Fin n₀) (Fin n₀) ℝ) (hH1 : ∀ v, H v v = 1)
    (hHe : ∀ e, H (src e) (tgt e) = -θ) (hHe' : ∀ e, H (tgt e) (src e) = -θ)
    {b : Fin n₀ → ℝ} {w : Ed → ℝ} (hb : ∀ v, 0 < b v) (hwt : ∀ e, 0 < w e) {σ : ℝ} (hσ : 0 < σ) (δ : ℝ) :
    ∑ x : Pt n₀ h Ed, ∑ y, H (fib src tgt x) (fib src tgt y) *
        (if y = x then ∑ z, |coh src tgt ℝ b w σ z x| else 2 * (1 - δ) * coh src tgt ℝ b w σ y x) =
      (∑ v, b v - 2 * (2 * θ - 1) * ∑ e, w e) - δ * ∑ x : Pt n₀ h Ed, ∑ y,
        (if y = x then 0 else 2 * H (fib src tgt x) (fib src tgt y) * coh src tgt ℝ b w σ y x) := by
  set Q := ∑ x : Pt n₀ h Ed, ∑ y,
    (if y = x then 0 else 2 * H (fib src tgt x) (fib src tgt y) * coh src tgt ℝ b w σ y x)
  have step1 : ∀ x y : Pt n₀ h Ed, H (fib src tgt x) (fib src tgt y) *
      (if y = x then ∑ z, |coh src tgt ℝ b w σ z x| else 2 * (1 - δ) * coh src tgt ℝ b w σ y x) =
      (if y = x then ∑ z, |coh src tgt ℝ b w σ z x| else 0) + (1 - δ) *
        (if y = x then 0 else 2 * H (fib src tgt x) (fib src tgt y) * coh src tgt ℝ b w σ y x) := by
    intro x y
    split_ifs with hyx
    · subst hyx; rw [hH1]; ring
    · ring
  have hstrong : ∀ x : Pt n₀ h Ed, ∑ y, (if Strong src tgt x y then σ else 0) =
      σ * (sdeg src tgt x : ℝ) := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sdeg, mul_comm]
  have key : ∑ x : Pt n₀ h Ed, ∑ y : Pt n₀ h Ed,
      (if y = x then ∑ z, |coh src tgt ℝ b w σ z x| else 0) + Q =
      ∑ v, b v - 2 * (2 * θ - 1) * ∑ e, w e := by
    have e1 : ∀ x : Pt n₀ h Ed, ∑ y : Pt n₀ h Ed,
        (if y = x then ∑ z, |coh src tgt ℝ b w σ z x| else 0) = ∑ y, |coh src tgt ℝ b w σ y x| := by
      intro x; rw [Finset.sum_ite_eq']; simp
    simp only [e1, Q, ← Finset.sum_add_distrib, abs_add_H src tgt H hH1 hHe hHe' hb hwt hσ,
      Finset.sum_sub_distrib, hstrong, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sum_weak (h := h) (fun (x _ : Pt n₀ h Ed) => (2 * θ - 1) * weakWt w x)]
    simp only [Finset.sum_add_distrib, sum_root, add_sub_cancel_right, weakWt, ← Finset.mul_sum]
    ring
  simp only [step1, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination key

end Pt
end Lift
end FactorWidthTwoPptChannelCompositions
