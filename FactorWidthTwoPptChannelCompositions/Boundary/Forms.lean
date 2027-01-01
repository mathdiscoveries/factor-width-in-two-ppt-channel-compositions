/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Boundary.Cone
public import Mathlib.Analysis.Complex.Basic

/-! # Complex quadratic forms of a supporting functional

For a real matrix `W` acting on complex vectors `z = x + i y` through `ℝ → ℂ`, the real part of
`z* W z` is `xᵀ W x + yᵀ W y`, and `(W z)_p = (W x)_p + i (W y)_p`. Consequently, if `W` is
symmetric and `Tr(W Z) ≥ 0` on `supportCone 𝒮` for a family `𝒮` closed under subsets, then
`Re(z* W z) ≥ 0` for every complex `z` with support in `𝒮` (property (W1) of Lemma 2.8 of the
written proof), and, when `W_pp = 1`, `‖(W z)_p‖² ≤ Re(z* W z)` for every complex `z` with
`supp z ∪ {p} ∈ 𝒮` (property (W4)), by the Cauchy–Schwarz inequality. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Boundary

open Matrix

variable {ι : Type*}

/-- Proof of Lemma 2.8 of the written proof, the identity `Re(z* W z) = xᵀ W x + yᵀ W y` for
`z = x + i y`, used there for `W₀`. -/
theorem re_star_dotProduct_map_mulVec [Fintype ι] (W : Matrix ι ι ℝ) (z : ι → ℂ) :
    (star z ⬝ᵥ (W.map ((↑) : ℝ → ℂ)) *ᵥ z).re =
      (fun i => (z i).re) ⬝ᵥ W *ᵥ (fun i => (z i).re) +
        (fun i => (z i).im) ⬝ᵥ W *ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Complex.re_sum, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Needed for Lemma 2.8(W4) of the written proof (splitting `(W z)_p` for `z = x + i y`). -/
theorem mulVec_map_apply_re [Fintype ι] (W : Matrix ι ι ℝ) (z : ι → ℂ) (p : ι) :
    (((W.map ((↑) : ℝ → ℂ)) *ᵥ z) p).re = (W *ᵥ fun i => (z i).re) p := by
  simp [mulVec, dotProduct, Complex.re_sum]

/-- Needed for Lemma 2.8(W4) of the written proof (splitting `(W z)_p` for `z = x + i y`). -/
theorem mulVec_map_apply_im [Fintype ι] (W : Matrix ι ι ℝ) (z : ι → ℂ) (p : ι) :
    (((W.map ((↑) : ℝ → ℂ)) *ᵥ z) p).im = (W *ᵥ fun i => (z i).im) p := by
  simp [mulVec, dotProduct, Complex.im_sum]

/-- Needed for the Cauchy–Schwarz inequality in the proof of Lemma 2.8(W4) of the written proof. -/
theorem quad_add_smul_single [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ} (hWs : Wᵀ = W)
    (x : ι → ℝ) (p : ι) (t : ℝ) :
    (x + t • Pi.single p 1) ⬝ᵥ W *ᵥ (x + t • Pi.single p 1) =
      x ⬝ᵥ W *ᵥ x + 2 * t * (W *ᵥ x) p + t ^ 2 * W p p := by
  have hsym : ∀ i j, W i j = W j i := fun i j => by rw [← transpose_apply W i j, hWs]
  have h1 : x ⬝ᵥ W.col p = (W *ᵥ x) p := by
    simp only [dotProduct, mulVec, col_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hsym, mul_comm]
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, single_one_dotProduct, smul_eq_mul, mulVec_single_one, h1, col_apply]
  ring

/-- Proof of Lemma 2.8(W4) of the written proof, the Cauchy–Schwarz step for real vectors. -/
theorem sq_mulVec_apply_le [Fintype ι] [DecidableEq ι] {𝒮 : Set (Set ι)}
    (h𝒮 : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) {W : Matrix ι ι ℝ} (hWs : Wᵀ = W)
    (hW : ∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace) {p : ι} (hpp : W p p = 1) {x : ι → ℝ}
    (hx : insert p {i | x i ≠ 0} ∈ 𝒮) : (W *ᵥ x) p ^ 2 ≤ x ⬝ᵥ W *ᵥ x := by
  have hsupp : {i | (x + (-(W *ᵥ x) p) • Pi.single p 1 : ι → ℝ) i ≠ 0} ⊆
      insert p {i | x i ≠ 0} := by
    intro i hi
    by_cases hip : i = p
    · exact Or.inl hip
    · right
      simpa [Pi.single_apply, hip] using hi
  have := quad_nonneg_of_trace hW (h𝒮 _ hx _ hsupp)
  rw [quad_add_smul_single hWs, hpp] at this
  nlinarith

/-- Lemma 2.8(W1) of the written proof. -/
theorem re_quad_nonneg [Fintype ι] {𝒮 : Set (Set ι)} (h𝒮 : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮)
    {W : Matrix ι ι ℝ} (hW : ∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace) {z : ι → ℂ}
    (hz : {i | z i ≠ 0} ∈ 𝒮) : 0 ≤ (star z ⬝ᵥ (W.map ((↑) : ℝ → ℂ)) *ᵥ z).re := by
  rw [re_star_dotProduct_map_mulVec]
  refine add_nonneg (quad_nonneg_of_trace hW (h𝒮 _ hz _ fun i hi h => hi ?_))
    (quad_nonneg_of_trace hW (h𝒮 _ hz _ fun i hi h => hi ?_)) <;> simp [h]

/-- Lemma 2.8(W4) of the written proof. -/
theorem norm_sq_mulVec_apply_le [Fintype ι] [DecidableEq ι] {𝒮 : Set (Set ι)}
    (h𝒮 : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) {W : Matrix ι ι ℝ} (hWs : Wᵀ = W)
    (hW : ∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace) {p : ι} (hpp : W p p = 1) {z : ι → ℂ}
    (hz : insert p {i | z i ≠ 0} ∈ 𝒮) :
    ‖((W.map ((↑) : ℝ → ℂ)) *ᵥ z) p‖ ^ 2 ≤ (star z ⬝ᵥ (W.map ((↑) : ℝ → ℂ)) *ᵥ z).re := by
  rw [re_star_dotProduct_map_mulVec, Complex.sq_norm, Complex.normSq_apply,
    mulVec_map_apply_re, mulVec_map_apply_im]
  have hre := sq_mulVec_apply_le h𝒮 hWs hW hpp (x := fun i => (z i).re)
    (h𝒮 _ hz _ (Set.insert_subset_insert fun i hi h => hi (by simp [h])))
  have him := sq_mulVec_apply_le h𝒮 hWs hW hpp (x := fun i => (z i).im)
    (h𝒮 _ hz _ (Set.insert_subset_insert fun i hi h => hi (by simp [h])))
  nlinarith

end FactorWidthTwoPptChannelCompositions.Boundary
