/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Rows
public import FactorWidthTwoPptChannelCompositions.Cones
public import Mathlib.Tactic.Linarith

/-! # `Y_φ` as a real Gram matrix

The diagonal of `Y_φ` (`(Y_φ)_00 = 1`, and `0 ≤ (Y_φ)_xx ≤ 144 M + 1` since a row of `R` has
squared norm at most `12`), the real matrix `Y_φ = f fᵀ + 12 M ∑_i R e_i (R e_i)ᵀ` over the index
set of `Rows`, and the consequence that `Y_φ` is positive semidefinite (Section 4.2 of the written
proof). Also the count of nonzero coordinates of a vector on `Fin N` as a sum over `range N`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap

open Finset Matrix

/-- Needed for the entries of `Y_φ` and for Lemma 4.1. -/
theorem slotSgn_cases (L : List (ℕ × Bool)) (s : ℕ) : slotSgn L s = 1 ∨ slotSgn L s = -1 := by
  unfold slotSgn; split_ifs <;> simp

/-- Needed for the entries of `Y_φ` (Section 4.2 of the written proof). -/
theorem coordSgn_cases (x : ℕ) : coordSgn x = 1 ∨ coordSgn x = -1 := by
  unfold coordSgn; split_ifs <;> simp

/-- Needed for the entries of `Y_φ` (Section 4.2 of the written proof). -/
private theorem ite_mul_bound (p : Prop) [Decidable p] (a b : ℤ) (ha : a = 1 ∨ a = -1)
    (hb : b = 1 ∨ b = -1) : -1 ≤ (if p then a * b else 0) ∧ (if p then a * b else 0) ≤ 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> split_ifs <;> norm_num

/-- Section 4.2 of the written proof, the bound on the squared norms of the rows of `R` (`12` in
place of `36`). -/
theorem rowDot_self_bounds (L : List (ℕ × Bool)) (M x : ℕ) :
    0 ≤ rowDot L M x x ∧ rowDot L M x x ≤ 12 := by
  by_cases h0 : coordKind M x = 0
  · simp [rowDot, h0]
  by_cases h5 : coordKind M x = 5
  · simp only [rowDot, h5, show ((5 : ℕ) = 0) ↔ False by decide, or_self, and_self, ite_true,
      ite_false]
    simp only [sum_range_succ, sum_range_zero, zero_add, ite_true]
    set c := coordIdx M x
    have b := fun r r' => ite_mul_bound (slotVar L (3 * c + r) = slotVar L (3 * c + r'))
      (slotSgn L (3 * c + r)) (slotSgn L (3 * c + r')) (slotSgn_cases L _) (slotSgn_cases L _)
    have s0 : slotSgn L (3 * c + 0) * slotSgn L (3 * c + 0) = 1 := by
      rcases slotSgn_cases L (3 * c + 0) with h | h <;> rw [h] <;> norm_num
    have s1 : slotSgn L (3 * c + 1) * slotSgn L (3 * c + 1) = 1 := by
      rcases slotSgn_cases L (3 * c + 1) with h | h <;> rw [h] <;> norm_num
    have s2 : slotSgn L (3 * c + 2) * slotSgn L (3 * c + 2) = 1 := by
      rcases slotSgn_cases L (3 * c + 2) with h | h <;> rw [h] <;> norm_num
    have b01 := b 0 1
    have b02 := b 0 2
    have b10 := b 1 0
    have b12 := b 1 2
    have b20 := b 2 0
    have b21 := b 2 1
    simp only [s0, s1, s2]
    constructor <;> linarith [b01.1, b01.2, b02.1, b02.2, b10.1, b10.2, b12.1, b12.2, b20.1,
      b20.2, b21.1, b21.2]
  · simp only [rowDot, h0, h5, or_self, ite_false, and_self, ite_true]
    have hs : coordSgn x * coordSgn x = 1 := by
      rcases coordSgn_cases x with h | h <;> rw [h] <;> norm_num
    rw [hs]
    split_ifs <;> norm_num

/-- Section 4.2 of the written proof (row `0` of `R` is zero). -/
theorem yEntry_zero_zero' (L : List (ℕ × Bool)) : yEntry L 0 0 = 1 := by
  simp [yEntry, rowDot, coordKind]

/-- Section 4.2 of the written proof, the bound on the entries of `Y_φ`, on the diagonal. -/
theorem yEntry_diag' (L : List (ℕ × Bool)) (x : ℕ) :
    0 ≤ yEntry L x x ∧ yEntry L x x ≤ 144 * (L.length / 3) + 1 := by
  obtain ⟨h1, h2⟩ := rowDot_self_bounds L (L.length / 3) x
  have hM : (0 : ℤ) ≤ (L.length / 3 : ℕ) := by positivity
  unfold yEntry
  constructor
  · have : 0 ≤ 12 * ((L.length / 3 : ℕ) : ℤ) * rowDot L (L.length / 3) x x := by positivity
    split_ifs <;> push_cast at * <;> linarith
  · have : 12 * ((L.length / 3 : ℕ) : ℤ) * rowDot L (L.length / 3) x x ≤
        144 * ((L.length / 3 : ℕ) : ℤ) := by nlinarith
    split_ifs <;> push_cast at * <;> linarith

/-! ## Real vectors -/

/-- The vector `f` on `Fin N`, `N = 25 M + 1`, `M = L.length / 3`: `f_x = fVal M x`. -/
def fR (L : List (ℕ × Bool)) : Fin (25 * (L.length / 3) + 1) → ℝ :=
  fun x => (fVal (L.length / 3) x : ℝ)

/-- The column `R e_i` of `R` on `Fin N`: its entry `x` is `R_x(i) = rowVal L M x i`. -/
def colR (L : List (ℕ × Bool)) (i : ℕ × ℕ) : Fin (25 * (L.length / 3) + 1) → ℝ :=
  fun x => (rowVal L (L.length / 3) x i : ℝ)

/-- Section 4.2 of the written proof, `Y_φ = f fᵀ + L R Rᵀ` with `L = 12 M`. -/
theorem yMat_real_eq (L : List (ℕ × Bool)) :
    (yMat L).map ((↑) : ℚ → ℝ) = vecMulVec (fR L) (fR L) +
      (12 * (L.length / 3 : ℕ) : ℝ) • ∑ i ∈ idxSet L (L.length / 3),
        vecMulVec (colR L i) (colR L i) := by
  ext x y
  simp only [map_apply, yMat, of_apply, Rat.cast_intCast, Matrix.add_apply, vecMulVec_apply,
    Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, fR, colR]
  rw [yEntry_eq_sum L x y x.isLt y.isLt]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_natCast, Int.cast_ofNat]

/-- Needed for the support counts in the proofs of Lemmas 4.2 and 4.3(a). -/
theorem card_fin_filter (N : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    (univ.filter fun x : Fin N => g x).card = ∑ x ∈ range N, if g x then 1 else 0 := by
  rw [card_filter]
  exact Fin.sum_univ_eq_sum_range (fun x => if g x then 1 else 0) N

/-- Needed for the positive semidefiniteness of `Y_φ` (Section 4.2 of the written proof). -/
theorem yMat_mem_GFW (L : List (ℕ × Bool)) :
    (yMat L).map ((↑) : ℚ → ℝ) ∈ GFW (Fin (25 * (L.length / 3) + 1)) (25 * (L.length / 3) + 1) := by
  have hc : ∀ v : Fin (25 * (L.length / 3) + 1) → ℝ,
      (univ.filter fun i => v i ≠ 0).card ≤ 25 * (L.length / 3) + 1 :=
    fun v => (card_filter_le _ _).trans (by simp)
  rw [yMat_real_eq]
  refine GFW_add_mem (GFW_vecMulVec _ (hc _)) (GFW_smul_mem ?_ (by positivity))
  exact GFW_sum_mem _ _ fun i _ => GFW_vecMulVec _ (hc _)

/-- Section 4.2 of the written proof. -/
theorem yMat_posSemidef' (L : List (ℕ × Bool)) :
    ((yMat L).map ((↑) : ℚ → ℝ)).PosSemidef :=
  GFW.posSemidef (yMat_mem_GFW L)

end FactorWidthTwoPptChannelCompositions.Gap
