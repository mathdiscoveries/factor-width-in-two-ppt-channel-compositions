/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Appendix

/-! # Appendix B, optimal scale for a fixed support

Projection gives a minimizer even when the restricted rows are linearly dependent.
Completing the square transfers the support test to the residual with first parameter one. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap
open Finset

variable (L : List (ℕ × Bool))
local notation "M" => (L.length / 3)
local notation "N" => (25 * M + 1)
variable (S : Finset (Fin (25 * (L.length / 3) + 1)))

/-- Squared residual outside a support at scale one. -/
def residual (w : ℕ × ℕ → ℝ) : ℝ :=
  ∑ x ∈ univ.filter (fun x : Fin N => x ∉ S), fVec L M 1 w x ^ 2

/-- Γ(S) of Appendix B. -/
noncomputable def supportGamma : ℝ := ⨅ w, residual L S w

theorem residual_nonneg (w : ℕ × ℕ → ℝ) : 0 ≤ residual L S w :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem gamma_le (w : ℕ × ℕ → ℝ) : supportGamma L S ≤ residual L S w :=
  ciInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact residual_nonneg L S u⟩ w

/-- Project onto the range of the variable part of F on the omitted coordinates. -/
theorem gamma_attained : ∃ w, residual L S w = supportGamma L S := by
  let T := univ.filter (fun x : Fin N => x ∉ S)
  let A : (ℕ × ℕ → ℝ) →ₗ[ℝ] EuclideanSpace ℝ T :=
    { toFun := fun w => WithLp.toLp 2 fun x => fMap L (0, w) x.val
      map_add' := by
        intro u v
        ext x
        rw [show (0, u + v) = ((0, u) : ℝ × (ℕ × ℕ → ℝ)) + (0, v) by simp, map_add]
        rfl
      map_smul' := by
        intro a u
        ext x
        rw [show (0, a • u) = a • ((0, u) : ℝ × (ℕ × ℕ → ℝ)) by simp, map_smul]
        rfl }
  let y : EuclideanSpace ℝ T := WithLp.toLp 2 fun x => -(fMap L (1, 0) x.val)
  have he (w) : residual L S w = ‖y - A w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ x ∈ T, (fMap L (1, w) x) ^ 2 = _
    rw [← Finset.sum_attach]
    refine sum_congr rfl fun x _ => ?_
    change (fMap L (1, w) x.val) ^ 2 = (-(fMap L (1, 0) x.val) - fMap L (0, w) x.val) ^ 2
    rw [show (1, w) = ((1, 0) : ℝ × (ℕ × ℕ → ℝ)) + (0, w) by simp, map_add,
      PiLp.add_apply]
    ring
  let U := LinearMap.range A
  obtain ⟨w, hw⟩ := LinearMap.mem_range.mp (Submodule.starProjection_apply_mem U y)
  refine ⟨w, le_antisymm (le_ciInf fun u => ?_) (gamma_le L S w)⟩
  rw [he, he, hw]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨x, rfl⟩; exact norm_nonneg _⟩
    (⟨A u, LinearMap.mem_range_self A u⟩ : U)

theorem gamma_nonneg : 0 ≤ supportGamma L S := le_ciInf (residual_nonneg L S)

/-- The omitted rows scale together. -/
theorem scale_residual (a : ℝ) (w : ℕ × ℕ → ℝ) :
    ∑ x ∈ univ.filter (fun x : Fin N => x ∉ S), fVec L M a (a • w) x ^ 2 =
      a ^ 2 * residual L S w := by
  rw [residual, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  change (fMap L (a, a • w) x) ^ 2 = a ^ 2 * (fMap L (1, w) x) ^ 2
  rw [show (a, a • w) = a • ((1, w) : ℝ × (ℕ × ℕ → ℝ)) by simp, map_smul,
    PiLp.smul_apply, smul_eq_mul, mul_pow]

/-- Complete the square, including the case of zero scale. -/
theorem least_scaled : IsLeast (objSet L S) (supportGamma L S / (1 + supportGamma L S)) := by
  set g := supportGamma L S
  have hg : 0 ≤ g := gamma_nonneg L S
  have hp : 0 < 1 + g := by positivity
  constructor
  · obtain ⟨w, hw⟩ := gamma_attained L S
    refine ⟨((1 + g)⁻¹, (1 + g)⁻¹ • w), ?_⟩
    dsimp only
    rw [scale_residual, hw, ← show g = supportGamma L S from rfl]
    field_simp
    ring
  rintro _ ⟨⟨a, u⟩, rfl⟩
  dsimp only
  have h : a ^ 2 * g ≤ ∑ x ∈ univ.filter (fun x : Fin N => x ∉ S), fVec L M a u x ^ 2 := by
    by_cases ha : a = 0
    · rw [ha, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact sum_nonneg fun _ _ => sq_nonneg _
    have h := mul_le_mul_of_nonneg_left (gamma_le L S (a⁻¹ • u)) (sq_nonneg a)
    rwa [← scale_residual, smul_inv_smul₀ ha] at h
  refine le_trans ?_ (add_le_add_right h ((1 - a) ^ 2))
  rw [div_le_iff₀ hp]
  nlinarith [sq_nonneg (1 - a * (1 + g))]

theorem mu_eq_gamma (h0 : 0 ∈ S) :
    mu L S = supportGamma L S / (1 + supportGamma L S) := by
  rw [lemmaB1b_eq L S h0, (least_scaled L S).csInf_eq]

theorem mu_attained (h0 : 0 ∈ S) : IsLeast (muSet L S) (mu L S) := by
  obtain ⟨p, hp⟩ := (least_scaled L S).1
  obtain ⟨v, hv, hv0, hle⟩ := lemmaB1b_le L S h0 p
  have hmin : mu L S ∈ lowerBounds (muSet L S) :=
    fun _ h => csInf_le (muSet_bddBelow L S) h
  refine ⟨⟨v, hv, hv0, le_antisymm (hmin ⟨v, hv, hv0, rfl⟩) ?_⟩, hmin⟩
  rwa [mu_eq_gamma L S h0, hp]

theorem psd_iff_gamma (h0 : 0 ∈ S) : TPsdOn L S ↔ 1 / 80 ≤ supportGamma L S := by
  have hg := gamma_nonneg L S
  rw [lemmaB1b L S h0, mu_eq_gamma L S h0, le_div_iff₀ (by positivity : 0 < 1 + supportGamma L S)]
  constructor <;> intro h <;> linarith

end FactorWidthTwoPptChannelCompositions.Gap
