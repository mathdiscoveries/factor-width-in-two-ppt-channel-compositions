/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Seed.Data
public import FactorWidthTwoPptChannelCompositions.Arith
public import FactorWidthTwoPptChannelCompositions.Approx.Bounds

/-! # Rational approximations of `α` in polynomial time

Step 3 of the map of Theorem C in the written proof asks for a rational `α'` with
`α ≤ α' ≤ α + ρ`. The written proof obtains it by bisection, using that `α` is algebraic
(Tarski–Seidenberg). Here it is obtained without that theorem: `Q = V_δ + α I` is a finite sum of
`z zᵀ` with admissible supports. For every candidate rounding of the vectors `z` to the grid of
step `1/(K (j+1))` (`K` fixed), adding the least multiple of `I` that makes the remainder
diagonally dominant gives a rational upper bound for `α` (shown with the supporting functional
`W`); the least of these bounds is within `1/(j+1)` of `α`. For a fixed seed the number of
candidates is a polynomial in `j`. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions

/-- A rational `α' ∈ [α, α + 1/(j+1)]` is computed in time polynomial in `j` (step 3 of the map of
Theorem C, replaced). -/
theorem exists_alphaApprox (S : Seed) :
    ∃ f : ℕ → ℚ, PolyTime (fun u : Unary => f u.val) ∧
      ∀ j : ℕ, S.α ≤ f j ∧ (f j : ℝ) ≤ S.α + 1 / (j + 1) := by
  obtain ⟨r, z, hz, hQ⟩ := S.Q_mem
  have hQ' : ∀ u v, seedV S.E S.δ u v + (if u = v then S.α else 0) = ∑ s, z s u * z s v := by
    intro u v
    have := congrFun (congrFun hQ u) v
    simpa only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Matrix.sum_apply, Matrix.vecMulVec_apply] using this
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ s u, |z s u| ≤ B := by
    refine ⟨⌈∑ s, ∑ u, |z s u|⌉₊, fun s u => le_trans ?_ (Nat.le_ceil _)⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun s => ∑ u, |z s u|)
      (fun s _ => Finset.sum_nonneg fun u _ => abs_nonneg _) (Finset.mem_univ s))
    exact Finset.single_le_sum (f := fun u => |z s u|) (fun u _ => abs_nonneg _)
      (Finset.mem_univ u)
  set K : ℕ := (S.m + 1) * (r * (2 * B + 1)) + 1 with hK
  refine ⟨fun j => Approx.approxVal (Approx.seedVq S.E S.δ) (fun s u => decide (z s u ≠ 0)) B K j,
    Approx.polyTime_approxVal _ _ _ _, fun j => ?_⟩
  obtain ⟨c, hc, hle⟩ := Approx.exists_cand_certVal_le S z B (K * (j + 1))
    (Nat.one_le_iff_ne_zero.2 (by positivity)) hB hQ'
  have hmem : Approx.certVal r (Approx.seedVq S.E S.δ) (K * (j + 1)) c ∈
      Approx.candVals (Approx.seedVq S.E S.δ) (fun s u => decide (z s u ≠ 0)) B K j :=
    List.mem_map_of_mem hc
  constructor
  · refine Approx.le_foldl_min (List.ne_nil_of_mem hmem) fun y hy => ?_
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hy
    exact Approx.alpha_le_certVal S z B _ hz hc'
  · refine ((Rat.cast_le (K := ℝ)).2 (Approx.foldl_min_le hmem)).trans (hle.trans ?_)
    have hj : (0 : ℝ) < j + 1 := by positivity
    have hKr : ((S.m : ℝ) + 1) * (r * (2 * B + 1)) + 1 = (K : ℝ) := by rw [hK]; push_cast; ring
    have hN : (((K * (j + 1) : ℕ) : ℝ)) = (K : ℝ) * (j + 1) := by push_cast; ring
    rw [hN, add_le_add_iff_left, div_le_div_iff₀ (by positivity) hj, ← hKr]
    nlinarith

end FactorWidthTwoPptChannelCompositions
