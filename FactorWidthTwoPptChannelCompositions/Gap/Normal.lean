/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Enumeration

/-! # Normal equations for the finite check in Appendix B

Each slot contributes a row, so repeated variables give the diagonal multiplicities.
Grouping the clause rows preserves the objective for every argument. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap.Normal
open Finset Matrix
noncomputable section

variable {ι : Type} [Fintype ι] (U V : Finset ℕ) (x r : ℕ → ι → ℝ) (σ s : ℕ → ℝ)

/-- Least squares on the retained slots and clauses. -/
def obj (w : ι → ℝ) : ℝ :=
  (∑ j ∈ U, (x j ⬝ᵥ w - σ j)^2) + (1 / 3) * ∑ c ∈ V, (r c ⬝ᵥ w + s c)^2

/-- The normal matrix, independent of the signs and shifts. -/
def gram : Matrix ι ι ℝ :=
  (∑ j ∈ U, vecMulVec (x j) (x j)) + (1 / 3 : ℝ) • ∑ c ∈ V, vecMulVec (r c) (r c)

/-- Right side of the normal equations. -/
def rhs : ι → ℝ := (∑ j ∈ U, σ j • x j) - (1 / 3 : ℝ) • ∑ c ∈ V, s c • r c

/-- Constant term before solving the normal equations. -/
def offset : ℝ := (∑ j ∈ U, σ j ^ 2) + (1 / 3) * ∑ c ∈ V, s c ^ 2

theorem bilinear (u v : ι → ℝ) :
    u ⬝ᵥ (gram U V x r *ᵥ v) = (∑ j ∈ U, (x j ⬝ᵥ u) * (x j ⬝ᵥ v)) +
      (1 / 3) * ∑ c ∈ V, (r c ⬝ᵥ u) * (r c ⬝ᵥ v) := by
  have rank (y : ι → ℝ) : vecMulVec y y *ᵥ v = (y ⬝ᵥ v) • y := by
    ext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [dotProduct_comm u]
  simp only [gram, add_mulVec, smul_mulVec, sum_mulVec, rank, add_dotProduct,
    smul_dotProduct, sum_dotProduct, smul_eq_mul]
  simp only [mul_comm]

theorem expand (w : ι → ℝ) :
    obj U V x r σ s w = offset U V σ s - 2 * (rhs U V x r σ s ⬝ᵥ w) +
      w ⬝ᵥ (gram U V x r *ᵥ w) := by
  rw [bilinear]
  have h₁ (u v : ℝ) : (u - v)^2 = u*u - 2*(v*u) + v^2 := by ring
  have h₂ (u v : ℝ) : (u + v)^2 = u*u + 2*(v*u) + v^2 := by ring
  simp only [obj, offset, rhs, h₁, h₂, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, sub_dotProduct, smul_dotProduct, sum_dotProduct, smul_eq_mul]
  ring

theorem gram_nonneg (w : ι → ℝ) : 0 ≤ w ⬝ᵥ (gram U V x r *ᵥ w) := by
  rw [bilinear]
  exact add_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_self_nonneg _))

/-- A clause can still detect a variable whose only slot was deleted. -/
theorem gram_pos (hx : ∀ w : ι → ℝ, w ≠ 0 →
    (∃ j ∈ U, x j ⬝ᵥ w ≠ 0) ∨ (∃ c ∈ V, r c ⬝ᵥ w ≠ 0)) :
    (gram U V x r).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun w hw => ?_
  · unfold IsHermitian
    ext i j
    simp [gram, Matrix.sum_apply, vecMulVec, mul_comm]
  simp only [star_trivial, bilinear]
  rcases hx w hw with ⟨j, hj, h⟩ | ⟨c, hc, h⟩
  · exact add_pos_of_pos_of_nonneg (sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨j, hj, mul_self_pos.mpr h⟩) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_self_nonneg _))
  · exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => mul_self_nonneg _)
      (mul_pos (by norm_num) (sum_pos' (fun _ _ => mul_self_nonneg _) ⟨c, hc, mul_self_pos.mpr h⟩))

/-- Completion of the square also works with any solution of a singular system. -/
theorem complete (z : ι → ℝ) (hz : gram U V x r *ᵥ z = rhs U V x r σ s) (w : ι → ℝ) :
    obj U V x r σ s w = offset U V σ s - rhs U V x r σ s ⬝ᵥ z +
      (w - z) ⬝ᵥ (gram U V x r *ᵥ (w - z)) := by
  have symm : z ⬝ᵥ (gram U V x r *ᵥ w) = w ⬝ᵥ (gram U V x r *ᵥ z) := by
    rw [bilinear, bilinear]; simp only [mul_comm]
  rw [expand, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, symm, hz,
    dotProduct_comm w (rhs U V x r σ s), dotProduct_comm z (rhs U V x r σ s)]
  ring



theorem inverse_min [DecidableEq ι] (hu : IsUnit (gram U V x r).det) :
    IsLeast (Set.range (obj U V x r σ s))
      (offset U V σ s - rhs U V x r σ s ⬝ᵥ ((gram U V x r)⁻¹ *ᵥ rhs U V x r σ s)) := by
  let z := (gram U V x r)⁻¹ *ᵥ rhs U V x r σ s
  have hz : gram U V x r *ᵥ z = rhs U V x r σ s := by
    unfold z
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  constructor
  · exact ⟨z, by rw [complete U V x r σ s z hz]; simp [z]⟩
  rintro _ ⟨w, rfl⟩
  rw [complete U V x r σ s z hz]
  exact le_add_of_nonneg_right (gram_nonneg ..)

/-- Grouping by clause row retains just the multiset of shifts in each group. -/
theorem group_clauses (w : ι → ℝ) :
    (∑ c ∈ V, (r c ⬝ᵥ w + s c)^2) =
      ∑ y ∈ V.image r, ((((V.filter fun c => r c = y).val.map s).map
        (fun a => (y ⬝ᵥ w + a)^2)).sum) := by
  rw [← sum_fiberwise_of_maps_to (g := r) (t := V.image r)
    (fun c hc => mem_image_of_mem r hc)]
  refine sum_congr rfl fun y _ => ?_
  rw [Multiset.map_map]
  exact sum_congr rfl fun c hc => by simp [(mem_filter.mp hc).2]

end
end FactorWidthTwoPptChannelCompositions.Gap.Normal
