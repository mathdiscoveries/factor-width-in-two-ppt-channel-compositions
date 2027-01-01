/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Extract.Claims
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Matrix.Mul

/-! # Sums used in the extraction

Identities and estimates for the proof of Lemma 3.3 of the written proof: the entries `(W z)_p`
and the forms `z* W z` of a real matrix `W` acting on complex vectors, summed over atoms, written
through the Gram sums `∑ s, z s i * conj (z' s j)`; the error of a weighted sum of entries; the
error of cropping in a Gram sum; and the size of the entries of the atoms from a diagonal entry of
their Gram sum. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Extract

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The entries `(W z)_p` used for the vectors `b_s` in the proof of Lemma 3.3. -/
theorem mulVec_map_apply (W : Matrix ι ι ℝ) (z : ι → ℂ) (p : ι) :
    ((W.map ((↑) : ℝ → ℂ)) *ᵥ z) p = ∑ i, (W p i : ℂ) * z i := by
  simp [Matrix.mulVec, dotProduct]

/-- The off-diagonal Gram entries `G_ab = (W Ṽ_ab W)_pp` in the proof of Lemma 3.3. -/
theorem sum_mulVec_mul_star {r : ℕ} (W : Matrix ι ι ℝ) (p : ι) (Z Z' : Fin r → ι → ℂ) :
    ∑ s, ((W.map ((↑) : ℝ → ℂ)) *ᵥ Z s) p * star (((W.map ((↑) : ℝ → ℂ)) *ᵥ Z' s) p) =
      ∑ i, ∑ j, ((W p i * W p j : ℝ) : ℂ) * ∑ s, Z s i * star (Z' s j) := by
  simp only [mulVec_map_apply, star_sum, star_mul']
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring

/-- The diagonal sums `∑ s, z̃_{s,a}* W z̃_{s,a} = Tr(W Ṽ_aa)` in the proof of Lemma 3.3. -/
theorem sum_star_dot_mulVec {r : ℕ} (W : Matrix ι ι ℝ) (Z : Fin r → ι → ℂ) :
    ∑ s, star (Z s) ⬝ᵥ ((W.map ((↑) : ℝ → ℂ)) *ᵥ Z s) =
      ∑ i, ∑ j, (W i j : ℂ) * ∑ s, Z s j * star (Z s i) := by
  simp only [dotProduct, mulVec_map_apply, Pi.star_apply, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

/-- The entrywise error (2) carried through the weights `W_pi W_pj` and `W_ij` in the proof of
Lemma 3.3. -/
theorem norm_weighted_sum_sub_le {κ : Type*} [Fintype κ] (c : ι → κ → ℝ) (A : ι → κ → ℂ)
    (B : ι → κ → ℝ) (E : ℝ) (h : ∀ i j, ‖A i j - B i j‖ ≤ E) :
    ‖∑ i, ∑ j, (c i j : ℂ) * A i j - ((∑ i, ∑ j, c i j * B i j : ℝ) : ℂ)‖ ≤
      (∑ i, ∑ j, |c i j|) * E := by
  have e : ∑ i, ∑ j, (c i j : ℂ) * A i j - ((∑ i, ∑ j, c i j * B i j : ℝ) : ℂ) =
      ∑ i, ∑ j, (c i j : ℂ) * (A i j - B i j) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

/-- One term of the cropping estimate before (2) in the proof of Lemma 3.3. -/
theorem norm_crop_mul_sub_le {τ : ℝ} (hτ : 0 ≤ τ) (z w : ℂ) :
    ‖z * star w - (if τ ≤ ‖z‖ then z else 0) * star (if τ ≤ ‖w‖ then w else 0)‖ ≤
      τ * (‖z‖ + ‖w‖) := by
  split_ifs with hz hw hw
  · simp; positivity
  · simp only [star_zero, mul_zero, sub_zero, norm_mul, norm_star]
    push Not at hw
    nlinarith [norm_nonneg z, norm_nonneg w]
  · simp only [zero_mul, sub_zero, norm_mul, norm_star]
    push Not at hz
    nlinarith [norm_nonneg z, norm_nonneg w]
  · simp only [zero_mul, sub_zero, norm_mul, norm_star]
    push Not at hz
    nlinarith [norm_nonneg z, norm_nonneg w]

/-- The cropping estimate before (2) in the proof of Lemma 3.3. -/
theorem norm_crop_gram_sub_le {r : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (z w : Fin r → ℂ) (Cz : ℝ)
    (hz : ∀ s, ‖z s‖ ≤ Cz) (hw : ∀ s, ‖w s‖ ≤ Cz) :
    ‖∑ s, (if τ ≤ ‖z s‖ then z s else 0) * star (if τ ≤ ‖w s‖ then w s else 0) -
      ∑ s, z s * star (w s)‖ ≤ r * (2 * τ * Cz) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ s, ‖(if τ ≤ ‖z s‖ then z s else 0) * star (if τ ≤ ‖w s‖ then w s else 0) -
        z s * star (w s)‖ ≤ ∑ _s : Fin r, 2 * τ * Cz := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_sub_rev]
        refine (norm_crop_mul_sub_le hτ (z s) (w s)).trans ?_
        nlinarith [hz s, hw s]
    _ = r * (2 * τ * Cz) := by simp

/-- Size of entries in the proof of Lemma 3.3. -/
theorem norm_sq_le_of_gram {r : ℕ} (w : Fin r → ℂ) (c e : ℝ)
    (h : ‖∑ s, w s * star (w s) - (c : ℂ)‖ ≤ e) (s : Fin r) : ‖w s‖ ^ 2 ≤ c + e := by
  have hsum : ∑ s, w s * star (w s) = ((∑ s, ‖w s‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    exact Complex.mul_conj' (w s)
  rw [hsum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have h1 : ‖w s‖ ^ 2 ≤ ∑ s, ‖w s‖ ^ 2 :=
    Finset.single_le_sum (f := fun s => ‖w s‖ ^ 2) (fun s _ => by positivity)
      (Finset.mem_univ s)
  linarith [le_abs_self (∑ s, ‖w s‖ ^ 2 - c)]

end Extract
end FactorWidthTwoPptChannelCompositions
