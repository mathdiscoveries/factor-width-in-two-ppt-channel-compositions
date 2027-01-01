/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Lift.Trace
public import FactorWidthTwoPptChannelCompositions.Lift.Compact
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Instances.Matrix

/-! # `E ≻ 0` for a large rational `σ`

Lemma 2.5 of the written proof, the part `E ≻ 0`, for the lift of `Lift/Graph.lean` and
`E = coh ℚ b w σ` of `Lift/Coherence.lean` with rational weights: if
`∑ v, b v c v ^ 2 + 2 ∑ e, w e c (src e) c (tgt e) > 0` for every real `c ≠ 0` on `Fin n₀`, then some
rational `σ > 0` makes `E`, read over `ℝ`, positive definite (`exists_posDef`). The proof writes `E = R₀ + σ Λ` with `Λ` the Laplacian of the strong
pairs, shows `Λ ⪰ 0` with kernel the vectors equal at the ends of all strong pairs (hence constant
on fibres), on which the form of `R₀` is the form above, and concludes by compactness
(`exists_nat_add_pos`). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift
namespace Pt

universe u

open Matrix

variable {n₀ h : ℕ} {Ed : Type u} [Fintype Ed] (src tgt : Ed → Fin n₀)

open Classical

/-- The Laplacian `Λ` of the strong pairs: diagonal entry the number of strong neighbours, entry
`-1` at the strong pairs. -/
noncomputable def lap : Matrix (Pt n₀ h Ed) (Pt n₀ h Ed) ℝ :=
  Matrix.of fun x y => (if x = y then (sdeg src tgt x : ℝ) else 0) -
    (if Strong src tgt x y then 1 else 0)

/-- The decomposition `E = R₀ + σ Λ` of Section 2.6 of the written proof. -/
theorem coh_eq_add (b : Fin n₀ → ℝ) (w : Ed → ℝ) (σ : ℝ) :
    coh (h := h) src tgt ℝ b w σ = coh src tgt ℝ b w 0 + σ • lap src tgt := by
  ext x y
  simp only [coh, lap, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  split_ifs <;> ring

/-- The step `Λ ⪰ 0` in the proof of Lemma 2.5 of the written proof. -/
theorem two_mul_lap_form (z : Pt n₀ h Ed → ℝ) :
    2 * (z ⬝ᵥ lap src tgt *ᵥ z) =
      ∑ x, ∑ y, (if Strong src tgt x y then (z x - z y) ^ 2 else 0) := by
  have hd : ∀ x : Pt n₀ h Ed,
      (sdeg src tgt x : ℝ) = ∑ y, (if Strong src tgt x y then (1 : ℝ) else 0) := by
    intro x; simp [sdeg, Finset.sum_boole]
  have hsymm : ∑ x, ∑ y, (if Strong src tgt x y then z y ^ 2 else 0) =
      ∑ x, ∑ y, (if Strong src tgt x y then z x ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have : Strong src tgt y x ↔ Strong src tgt x y := ⟨strong_symm src tgt, strong_symm src tgt⟩
    simp only [this]
  have pt : ∀ x y, (if Strong src tgt x y then (z x - z y) ^ 2 else 0) =
      (if Strong src tgt x y then z x ^ 2 else 0) + (if Strong src tgt x y then z y ^ 2 else 0) -
        2 * (if Strong src tgt x y then z x * z y else 0) := by
    intro x y; split_ifs <;> ring
  have row : ∀ x, z x * ∑ y, lap src tgt x y * z y =
      ∑ y, ((if Strong src tgt x y then z x ^ 2 else 0) -
        (if Strong src tgt x y then z x * z y else 0)) := by
    intro x
    simp only [lap, Matrix.of_apply, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hd, Finset.sum_mul, mul_sub, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    · refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
  simp only [dotProduct, mulVec, row, pt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    hsymm, ← Finset.mul_sum]
  ring

/-- The step `Λ ⪰ 0` in the proof of Lemma 2.5 of the written proof. -/
theorem lap_form_nonneg (z : Pt n₀ h Ed → ℝ) : 0 ≤ z ⬝ᵥ lap src tgt *ᵥ z := by
  have := two_mul_lap_form src tgt z
  have hs : 0 ≤ ∑ x, ∑ y, (if Strong src tgt x y then (z x - z y) ^ 2 else 0) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  linarith

/-- The kernel of `Λ` in the proof of Lemma 2.5 of the written proof. -/
theorem eq_of_lap_form_eq_zero (z : Pt n₀ h Ed → ℝ) (hz : z ⬝ᵥ lap src tgt *ᵥ z = 0)
    (x y : Pt n₀ h Ed) (hxy : Strong src tgt x y) : z x = z y := by
  have h2 := two_mul_lap_form src tgt z
  rw [hz, mul_zero] at h2
  have hnn : ∀ x y : Pt n₀ h Ed, 0 ≤ (if Strong src tgt x y then (z x - z y) ^ 2 else 0) :=
    fun x y => by split_ifs <;> positivity
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => hnn x y).mp h2.symm x (Finset.mem_univ _)
  have hxy' := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hnn x y).mp hx y (Finset.mem_univ _)
  rw [ite_eq_left_iff.mpr (fun h' => absurd hxy h')] at hxy'
  nlinarith [sq_nonneg (z x - z y)]

/-- The step `xᵀ R₀ x = cᵀ B c` for `x = c ∘ π` in the proof of Lemma 2.5 of the written proof. -/
theorem form_R0 (b : Fin n₀ → ℝ) (w : Ed → ℝ) (z : Pt n₀ h Ed → ℝ)
    (hz : ∀ x, z x = z (.root (fib src tgt x))) :
    z ⬝ᵥ coh src tgt ℝ b w 0 *ᵥ z = ∑ v, b v * z (.root v) ^ 2 +
      2 * ∑ e, w e * (z (.root (src e)) * z (.root (tgt e))) := by
  have pt : ∀ x y, z x * (coh src tgt ℝ b w 0 x y * z y) =
      (if y = x then rootWt b x * z x ^ 2 else 0) +
        (if Weak x y then weakWt w x * (z x * z y) else 0) := by
    intro x y
    simp only [coh, Matrix.of_apply, zero_mul, add_zero]
    by_cases hyx : y = x
    · subst hyx
      simp only [ite_true, not_weak_self, ite_false, add_zero, ite_self, sub_zero]
      ring
    · have : ¬ x = y := fun h' => hyx h'.symm
      simp only [this, hyx, ite_false, zero_add]
      split_ifs <;> ring
  simp only [dotProduct, mulVec, Finset.mul_sum, pt, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sum_weak]
  rw [sum_eq (fun x => rootWt b x * z x ^ 2)]
  simp only [rootWt, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hz (.a e h le_rfl), hz (.f e)]
  simp only [fib, weakWt]
  ring

/-- Lemma 2.5 of the written proof, the part `E ≻ 0`. -/
theorem exists_posDef (b : Fin n₀ → ℚ) (w : Ed → ℚ) (hB : ∀ c : Fin n₀ → ℝ, c ≠ 0 →
      0 < ∑ v, (b v : ℝ) * c v ^ 2 + 2 * ∑ e, (w e : ℝ) * (c (src e) * c (tgt e))) :
    ∃ σ : ℚ, 0 < σ ∧ ((coh (h := h) src tgt ℚ b w σ).map ((↑) : ℚ → ℝ)).PosDef := by
  have hcont : ∀ M : Matrix (Pt n₀ h Ed) (Pt n₀ h Ed) ℝ, Continuous fun z => z ⬝ᵥ M *ᵥ z :=
    fun M => continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hsc : ∀ M : Matrix (Pt n₀ h Ed) (Pt n₀ h Ed) ℝ, ∀ (c : ℝ) z,
      (c • z) ⬝ᵥ M *ᵥ (c • z) = c ^ 2 * (z ⬝ᵥ M *ᵥ z) := by
    intro M c z
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨N, hN⟩ := exists_nat_add_pos (fun z => z ⬝ᵥ
      coh src tgt ℝ (fun v => (b v : ℝ)) (fun e => (w e : ℝ)) 0 *ᵥ z)
    (fun z => z ⬝ᵥ lap src tgt *ᵥ z) (hcont _) (hcont _) (hsc _) (hsc _)
    (lap_form_nonneg src tgt) (by
      intro z hz0 hz
      have hzr := eq_root_of_strong src tgt z (eq_of_lap_form_eq_zero src tgt z hz)
      rw [form_R0 src tgt _ _ z hzr]
      apply hB
      intro hc
      apply hz0
      funext x
      rw [hzr x]
      exact congrFun hc (fib src tgt x))
  refine ⟨N + 1, by positivity, ?_⟩
  rw [coh_map_cast]
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun z hz => ?_⟩
  · exact Matrix.IsHermitian.ext fun x y => by simp [coh_symm]
  · rw [star_trivial, coh_eq_add, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
    have h1 := hN z hz
    have h2 := lap_form_nonneg src tgt z
    push_cast
    nlinarith

end Pt
end Lift
end FactorWidthTwoPptChannelCompositions
