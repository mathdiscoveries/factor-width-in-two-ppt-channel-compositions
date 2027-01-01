/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encoding.Defs

/-! # Positivity of the normalizing sums

The column sums `c_j` of `Â` and the sums `f_j` of Lemma 3.4 of the written proof are positive,
so the diagonal filters `g_j = c_j^{-1/2}` and `g'_j = f_j^{-1/2}` exist. This is used in the
proofs of Theorems A and C. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Positive

open Matrix

variable {ι : Type*} [Fintype ι]

/-- The exponents `a` vanish on the diagonal (antisymmetry). -/
theorem seed_a_self (S : Seed) (i : Fin S.m) : S.a i i = 0 := by
  have := S.a_anti i i
  omega

theorem seed_D_nonneg (S : Seed) (i j : Fin S.m) : 0 ≤ S.D i j := abs_nonneg _

theorem seed_D_self_pos (S : Seed) (i : Fin S.m) : 0 < S.D i i := by
  have h := S.E_posDef.diag_pos (i := i)
  simp only [Matrix.map_apply] at h
  simp only [Seed.D, Matrix.of_apply]
  exact abs_pos.mpr h.ne'

theorem seed_P_nonneg (S : Seed) {t : ℝ} (ht : 0 < t) (i j : Fin S.m) : 0 ≤ S.P t i j := by
  simp only [Seed.P, Matrix.mul_apply, Seed.At, Matrix.of_apply]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (zpow_nonneg ht.le _) (seed_D_nonneg S z j)

theorem encA_nonneg (S : Seed) (n : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (x y : Idx n S.m) :
    0 ≤ encA S n t s x y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [encA, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply]
  · split_ifs <;> first | exact zpow_nonneg ht.le _ | exact hs | exact le_rfl
  all_goals (try split_ifs) <;> norm_num

theorem encA_self (S : Seed) (n : ℕ) (t s : ℝ) (x : Idx n S.m) : encA S n t s x x = 1 := by
  rcases x with x | x <;>
    simp [encA, seed_a_self]

/-- A column sum of a nonnegative matrix with a positive diagonal entry is positive. -/
theorem colSum_pos_of {M : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ M i j) (j : ι) (hj : 0 < M j j) :
    0 < colSum M j :=
  lt_of_lt_of_le hj (Finset.single_le_sum (fun i _ => h0 i j) (Finset.mem_univ j))

theorem colSum_encA_pos (S : Seed) (n : ℕ) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (j : Idx n S.m) : 0 < colSum (encA S n t s) j :=
  colSum_pos_of (encA_nonneg S n ht hs) j (by rw [encA_self]; exact one_pos)

/-- The entries of the blocks `R^a` are nonnegative; for the diagonal entries `R^a_pp` this uses
that `X̄` is positive semidefinite and `(n - 1) s² ≤ α'`. -/
theorem encR_nonneg (S : Seed) (n : ℕ) {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef)
    {t α' s : ℝ} (κ : ℕ) (ht : 0 < t) (hα : 0 ≤ α') (hR : ((n : ℝ) - 1) * s ^ 2 ≤ α')
    (x y : Fin n × Fin S.m) : 0 ≤ encR S n Xb t α' s κ x y := by
  simp only [encR, Matrix.of_apply]
  split_ifs
  · have := hX.diag_nonneg (i := x.1)
    nlinarith [sq_nonneg s]
  · simpa using hα
  · exact mul_nonneg (Nat.cast_nonneg _) (seed_P_nonneg S ht _ _)
  · exact le_rfl

theorem encD_nonneg (S : Seed) (n : ℕ) {Xb : Matrix (Fin n) (Fin n) ℝ} (hX : Xb.PosSemidef)
    {t α' s : ℝ} (κ : ℕ) (ht : 0 < t) (hs : 0 ≤ s) (hα : 0 ≤ α')
    (hR : ((n : ℝ) - 1) * s ^ 2 ≤ α') (x y : Idx n S.m) : 0 ≤ encD S n Xb t α' s κ x y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [encD, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply, Matrix.one_apply]
  · split_ifs
    · exact seed_D_nonneg S _ _
    · exact hs
    · exact le_rfl
  · exact le_rfl
  · exact encR_nonneg S n hX κ ht hα hR x y
  · split_ifs <;> norm_num

theorem encD_self_pos (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (t α' s : ℝ) (κ : ℕ)
    (x : Idx n S.m) : 0 < encD S n Xb t α' s κ x x := by
  rcases x with x | x
  · simpa [encD] using seed_D_self_pos S x.2
  · simp [encD]

/-- The sum `f_j` of Lemma 3.4 is positive for a nonnegative matrix with positive entry `(j, j)`,
when `g_j ≠ 0`. -/
theorem fVec_pos_of {M : Matrix ι ι ℝ} (h0 : ∀ i j, 0 ≤ M i j) (g : ι → ℝ) (j : ι)
    (hj : 0 < M j j) (hg : g j ≠ 0) : 0 < fVec M g j := by
  have hle : (g j)⁻¹ ^ 2 * M j j ≤ fVec M g j :=
    Finset.single_le_sum (f := fun i => (g i)⁻¹ ^ 2 * M i j)
      (fun i _ => mul_nonneg (sq_nonneg _) (h0 i j)) (Finset.mem_univ j)
  have hg' : (g j)⁻¹ ≠ 0 := inv_ne_zero hg
  exact lt_of_lt_of_le (mul_pos (by positivity) hj) hle

/-- With `s = c₀ / n` and `c₀² ≤ α'`, the condition `(n - 1) s² ≤ α'` of `encR_nonneg` holds. -/
theorem encR_cond {n : ℕ} (hn : 1 ≤ n) {c₀ α' : ℝ} (hc : c₀ ^ 2 ≤ α') :
    ((n : ℝ) - 1) * (c₀ / n) ^ 2 ≤ α' := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  have h1 : ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith [sq_nonneg c₀]

end FactorWidthTwoPptChannelCompositions.Positive
