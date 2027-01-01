/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! # Quadratic forms of `H ∘ π`

Section 2.8 of the written proof: for a map `π : Ω → ι` of finite types, a real matrix `H` on
`ι` and a real vector `z` on `Ω`, `zᵀ (H ∘ π) z = cᵀ H c` with `c i = ∑_{π u = i} z u`; and
`c i = 0` for every `i` outside the image under `π` of the support of `z`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift

open Matrix

/-- The fibre sums `c i = ∑_{π u = i} z u` of Section 2.8. -/
def fibreSum {Ω ι : Type*} [Fintype Ω] [DecidableEq ι] (π : Ω → ι) (z : Ω → ℝ) (i : ι) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => π x = i), z x

/-- The step `z*H̃z = c*H[π(S)]c` of Section 2.8 of the written proof. -/
theorem form_comp {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] (π : Ω → ι)
    (H : Matrix ι ι ℝ) (z : Ω → ℝ) :
    z ⬝ᵥ (Matrix.of fun x y => H (π x) (π y)) *ᵥ z = fibreSum π z ⬝ᵥ H *ᵥ fibreSum π z := by
  have inner : ∀ i, ∑ y, H i (π y) * z y = ∑ j, H i j * fibreSum π z j := by
    intro i
    rw [← Finset.sum_fiberwise Finset.univ π]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fibreSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [(Finset.mem_filter.mp hy).2]
  simp only [dotProduct, mulVec, Matrix.of_apply, inner]
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fibreSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

/-- Used with Lemma 2.7 in Section 2.8 of the written proof. -/
theorem fibreSum_eq_zero {Ω ι : Type*} [Fintype Ω] [DecidableEq ι] (π : Ω → ι) (z : Ω → ℝ)
    (i : ι) (hi : i ∉ (Finset.univ.filter fun x => z x ≠ 0).image π) : fibreSum π z i = 0 := by
  refine Finset.sum_eq_zero fun x hx => ?_
  by_contra hzx
  exact hi (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzx⟩,
    (Finset.mem_filter.mp hx).2⟩)

end Lift
end FactorWidthTwoPptChannelCompositions
