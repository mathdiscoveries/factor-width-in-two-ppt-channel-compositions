/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.Product

/-! # The population bounds for the extraction

The bounds (3) in the proof of Lemma 3.3 of the written proof, for `0 < t ≤ 1`, `0 ≤ s ≤ 1` and a
population `P̂ + Ñ` with `Ñ ≤ t²` entrywise. Inside every block `a` the entry at
`((a, i), (a, j))` with `i ≠ j` is `≤ C₀ t^{h_ij}`. For distinct blocks `a ≠ b` the entry at `((a, i), (b, p))`
with `i ≠ p` is `≤ C₀ t^{h_ip}`, the entry at `((b, p), (a, j))` with `j ≠ p` is `≤ C₀ t^{h_pj}`,
and the entry at `((a, i), (b, j))` with `i ≠ p` and `j ≠ p` is `≤ t²`. Diagonal entries and the
entries at `((a, p), (b, p))` are not bounded here. Here `C₀ = (1 + κ) colTot + colTot + 2` (in
place of `(1 + κ) col_max + D_max + 2`). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable (S : Seed) {n : ℕ}

/-- The constant `C₀` of Section 3.3, with `colTot` in place of `col_max` and `D_max`. -/
noncomputable def cZero (κ : ℕ) : ℝ := (1 + κ) * colTot S + colTot S + 2

/-- The constant `C₀` is admissible for `extraction`. -/
theorem one_le_cZero (κ : ℕ) : 1 ≤ cZero S κ := by
  have := colTot_nonneg S
  have : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  simp only [cZero]; nlinarith

/-- Section 3.6: `t² ≤ t^h` for `h ≤ 1` and `0 < t ≤ 1`. -/
theorem sq_le_zpow {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u v : Fin S.m) :
    t ^ 2 ≤ t ^ S.h u v := by
  have h1 : S.h u v ≤ 2 := by have := h_abs S u v; rw [abs_le] at this; omega
  have := zpow_le_zpow_right_of_le_one₀ ht ht1 h1
  simpa using this

/-- Bounds (3) in the proof of Lemma 3.3 of the written proof. -/
theorem pop_bounds {Xb : Matrix (Fin n) (Fin n) ℝ} {t α' s : ℝ} (κ : ℕ) (ht : 0 < t)
    (ht1 : t ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (Nt : Matrix (Idx n S.m) (Idx n S.m) ℝ)
    (hN : ∀ x y, Nt x y ≤ t ^ 2) :
    (∀ a i j, i ≠ j → (encA S n t s * encD S n Xb t α' s κ + Nt) (Sum.inl (a, i))
      (Sum.inl (a, j)) ≤ cZero S κ * t ^ S.h i j) ∧
    (∀ a b i, a ≠ b → i ≠ S.p → (encA S n t s * encD S n Xb t α' s κ + Nt) (Sum.inl (a, i))
      (Sum.inl (b, S.p)) ≤ cZero S κ * t ^ S.h i S.p) ∧
    (∀ a b j, a ≠ b → j ≠ S.p → (encA S n t s * encD S n Xb t α' s κ + Nt) (Sum.inl (b, S.p))
      (Sum.inl (a, j)) ≤ cZero S κ * t ^ S.h S.p j) ∧
    (∀ a b i j, a ≠ b → i ≠ S.p → j ≠ S.p → (encA S n t s * encD S n Xb t α' s κ + Nt)
      (Sum.inl (a, i)) (Sum.inl (b, j)) ≤ t ^ 2) := by
  have hT := colTot_nonneg S
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  refine ⟨fun a i j hij => ?_, fun a b i hab hi => ?_, fun a b j hab hj => ?_,
    fun a b i j hab hi hj => ?_⟩
  · have hnp : ¬ (i = S.p ∧ j = S.p) := fun h => hij (h.1.trans h.2.symm)
    rw [Matrix.add_apply, encP_eq, fromBlocks_apply₁₁, Matrix.add_apply, mainAD_same,
      if_neg hnp, add_zero]
    simp only [encR, of_apply, ite_true, if_neg hij]
    have h1 := P_le S ht ht1 i j
    have h2 := col_le_colTot S j
    have htp : 0 < t ^ S.h i j := zpow_pos ht _
    have h3 : S.P t i j ≤ colTot S * t ^ S.h i j :=
      h1.trans (mul_le_mul_of_nonneg_right h2 htp.le)
    have h4 := (hN (Sum.inl (a, i)) (Sum.inl (a, j))).trans (sq_le_zpow S ht ht1 i j)
    simp only [cZero]
    nlinarith [mul_le_mul_of_nonneg_left h3 hκ0]
  · have hnp : ¬ (i = S.p ∧ S.p = S.p) := fun h => hi h.1
    rw [Matrix.add_apply, encP_eq, fromBlocks_apply₁₁, Matrix.add_apply,
      mainAD_diff S t s hab i S.p hnp, if_pos rfl, if_neg hi, add_zero]
    have hR : encR S n Xb t α' s κ (a, i) (b, S.p) = 0 := by simp [encR, hab]
    rw [hR, add_zero]
    have htp : 0 < t ^ S.h i S.p := zpow_pos ht _
    have h1 : t ^ S.a i S.p ≤ t ^ S.h i S.p :=
      zpow_le_zpow_right_of_le_one₀ ht ht1 (h_le_a S i S.p)
    have h2 : s * t ^ S.a i S.p ≤ t ^ S.h i S.p := by
      calc s * t ^ S.a i S.p ≤ 1 * t ^ S.h i S.p :=
            mul_le_mul hs1 h1 (zpow_pos ht _).le zero_le_one
        _ = _ := one_mul _
    have h4 := (hN (Sum.inl (a, i)) (Sum.inl (b, S.p))).trans (sq_le_zpow S ht ht1 i S.p)
    simp only [cZero]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) hT) htp.le,
      mul_nonneg hT htp.le]
  · have hnp : ¬ (S.p = S.p ∧ j = S.p) := fun h => hj h.2
    rw [Matrix.add_apply, encP_eq, fromBlocks_apply₁₁, Matrix.add_apply,
      mainAD_diff S t s (Ne.symm hab) S.p j hnp, if_neg hj, if_pos rfl, zero_add]
    have hR : encR S n Xb t α' s κ (b, S.p) (a, j) = 0 := by simp [encR, Ne.symm hab]
    rw [hR, add_zero]
    have htp : 0 < t ^ S.h S.p j := zpow_pos ht _
    have h2 : s * S.D S.p j ≤ colTot S * t ^ S.h S.p j := by
      by_cases hE : S.E S.p j = 0
      · simp only [Seed.D, of_apply, hE, Rat.cast_zero, abs_zero, mul_zero]
        exact mul_nonneg hT htp.le
      · have h1 : 1 ≤ t ^ S.h S.p j := one_le_zpow_of_nonpos₀ ht ht1 (h_nonpos S S.p j hE)
        have h3 := D_le_colTot S S.p j
        have h5 := D_nonneg S S.p j
        calc s * S.D S.p j ≤ 1 * colTot S := mul_le_mul hs1 h3 h5 zero_le_one
          _ ≤ colTot S * t ^ S.h S.p j := by nlinarith
    have h4 := (hN (Sum.inl (b, S.p)) (Sum.inl (a, j))).trans (sq_le_zpow S ht ht1 S.p j)
    simp only [cZero]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + κ) hT) htp.le]
  · have hnp : ¬ (i = S.p ∧ j = S.p) := fun h => hi h.1
    rw [Matrix.add_apply, encP_eq, fromBlocks_apply₁₁, Matrix.add_apply,
      mainAD_diff S t s hab i j hnp, if_neg hj, if_neg hi, add_zero]
    have hR : encR S n Xb t α' s κ (a, i) (b, j) = 0 := by simp [encR, hab]
    rw [hR, add_zero, zero_add]
    exact hN _ _

end FactorWidthTwoPptChannelCompositions.Encode
