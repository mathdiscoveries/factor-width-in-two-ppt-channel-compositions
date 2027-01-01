/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.Product

/-! # Further seed constants

The paragraph "Further seed constants" of Section 5 of the written proof: for `0 < t ≤ 1`, `0 ≤
s`, `n s ≤ 1`, `2 s² ≤ 1`, `α' ≤ α + 1` and `X̄_aa ≤ 1` for every `a`, the column sums of `Â` are
at most `(m + 1) / t`, the entries of `D̂` at most `C₉ / t` and its column sums at most `C₁₀ / t`,
where `C₉ = colTot + α + 3 + κ colTot` and `C₁₀ = colTot + 1 + m (α + 2) + m κ colTot` (with
`colTot` in place of `col_max` and `D_max`). With `M_ij = 2 c_i D̂_ij + 4 f_j` and `C ≥ 2 (m + 1)
C₉ + 8 (m + 1) C₁₀` (playing the role of `C₁₁`), the noise satisfies, under the same conditions,
`(ν + ε) M_ij ≤ (1 - ε)² t²` whenever the entries of `D̂` are nonnegative, `0 ≤ ν`, `0 ≤ ε ≤ 1/2`,
`(ν + ε) 8 C ≤ 2 t⁵`, and the filter `g` has positive entries with `c_j g_j² ≥ 1/2` for every `j`.
-/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable (S : Seed) {n : ℕ}

/-- The constant `C₉` of Section 5 (with `colTot` in place of `col_max` and `D_max`). -/
noncomputable def cNine (κ : ℕ) : ℝ := colTot S + S.α + 3 + κ * colTot S

/-- The constant `C₁₀` of Section 5 (with `colTot` in place of `col_max`). -/
noncomputable def cTen (κ : ℕ) : ℝ := colTot S + 1 + S.m * (S.α + 2) + S.m * κ * colTot S

/-- Section 5: every factor `t^(a_uz)` is at most `1/t`. -/
theorem zpow_a_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u z : Fin S.m) : t ^ S.a u z ≤ t⁻¹ := by
  have h1 : -1 ≤ S.a u z := by have := S.a_abs u z; rw [abs_le] at this; exact this.1
  have := zpow_le_zpow_right_of_le_one₀ ht ht1 h1
  simpa using this

/-- Section 5: every factor `t^(h_uv)` is at most `1/t`. -/
theorem zpow_h_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u z : Fin S.m) : t ^ S.h u z ≤ t⁻¹ := by
  have h1 : -1 ≤ S.h u z := by have := h_abs S u z; rw [abs_le] at this; exact this.1
  have := zpow_le_zpow_right_of_le_one₀ ht ht1 h1
  simpa using this

/-- Section 5: the column sums of `Â` are at most `(m + 1) / t`. -/
theorem encA_colSum_le {t s : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hns : n * s ≤ 1)
    (j : Idx n S.m) : colSum (encA S n t s) j ≤ (S.m + 1) / t := by
  have h1t : 1 ≤ t⁻¹ := one_le_inv_iff₀.mpr ⟨ht, ht1⟩
  have hm : (3 : ℝ) ≤ S.m := by exact_mod_cast S.three_le
  rw [div_eq_mul_inv]
  rcases j with ⟨b, j⟩ | w
  · simp only [colSum, Fintype.sum_sum_type, encA, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
      Matrix.zero_apply, Finset.sum_const_zero, add_zero, of_apply]
    calc ∑ x : Fin n × Fin S.m, (if x.1 = b then t ^ S.a x.2 j
          else if x.2 = S.p ∧ j = S.p then s else 0)
        ≤ ∑ x : Fin n × Fin S.m, ((if x.1 = b then t⁻¹ else 0) + if x.2 = S.p then s else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          split_ifs <;> first | linarith [zpow_a_le S ht ht1 x.2 j] | (exfalso; tauto) | skip
          all_goals linarith [zpow_a_le S ht ht1 x.2 j]
      _ = S.m * t⁻¹ + n * s := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
          simp
      _ ≤ (S.m + 1) * t⁻¹ := by nlinarith
  · simp [colSum, Fintype.sum_sum_type, encA, one_apply]
    nlinarith

/-- Section 5: the bound on the entries of `R` behind the constants `C₉` and `C₁₀`. -/
theorem encR_le {Xb : Matrix (Fin n) (Fin n) ℝ} (hX1 : ∀ a, Xb a a ≤ 1) {t α' s : ℝ} (κ : ℕ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hs2 : 2 * s ^ 2 ≤ 1) (hα1 : α' ≤ S.α + 1) (x y) :
    encR S n Xb t α' s κ x y ≤ if x.1 = y.1 then S.α + 2 + κ * colTot S * t⁻¹ else 0 := by
  have hT := colTot_nonneg S
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h1t : 1 ≤ t⁻¹ := one_le_inv_iff₀.mpr ⟨ht, ht1⟩
  have hS := S.α_pos
  simp only [encR, of_apply]
  split_ifs with h1 h2 h3
  · have := hX1 x.1
    have : (0 : ℝ) ≤ ((n : ℝ) - 1) * s ^ 2 ∨ (n : ℝ) = 0 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · right; simp [h]
      · left; have : (1 : ℝ) ≤ n := by exact_mod_cast h
        nlinarith [sq_nonneg s]
    rcases this with h | h
    · nlinarith [sq_nonneg s, mul_nonneg hκ hT]
    · exact absurd h (by exact_mod_cast (Fin.pos x.1).ne')
  · nlinarith [mul_nonneg (mul_nonneg hκ hT) (inv_pos.mpr ht).le]
  · have h4 := P_le S ht ht1 x.2 y.2
    have h5 := col_le_colTot S y.2
    have h6 := zpow_h_le S ht ht1 x.2 y.2
    have h7 : S.P t x.2 y.2 ≤ colTot S * t⁻¹ :=
      h4.trans (mul_le_mul h5 h6 (zpow_pos ht _).le hT)
    nlinarith [mul_le_mul_of_nonneg_left h7 hκ]
  · exact le_rfl

/-- Section 5: the entries of `D̂` are at most `C₉ / t`. -/
theorem encD_le {Xb : Matrix (Fin n) (Fin n) ℝ} (hX1 : ∀ a, Xb a a ≤ 1) {t α' s : ℝ} (κ : ℕ)
    (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hs2 : 2 * s ^ 2 ≤ 1)
    (hα1 : α' ≤ S.α + 1) (x y : Idx n S.m) :
    encD S n Xb t α' s κ x y ≤ cNine S κ / t := by
  have hT := colTot_nonneg S
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h1t : 1 ≤ t⁻¹ := one_le_inv_iff₀.mpr ⟨ht, ht1⟩
  have hS := S.α_pos
  have hC : 1 ≤ cNine S κ := by simp only [cNine]; nlinarith [mul_nonneg hκ hT]
  have hCt : cNine S κ ≤ cNine S κ / t := by
    rw [div_eq_mul_inv]; nlinarith
  rcases x with x | x <;> rcases y with y | y
  · simp only [encD, fromBlocks_apply₁₁, of_apply]
    refine le_trans ?_ hCt
    split_ifs
    · have := D_le_colTot S x.2 y.2; simp only [cNine]; nlinarith [mul_nonneg hκ hT]
    · simp only [cNine]; nlinarith [mul_nonneg hκ hT]
    · linarith
  · simp only [encD, fromBlocks_apply₁₂, Matrix.zero_apply]; linarith
  · simp only [encD, fromBlocks_apply₂₁]
    refine (encR_le S hX1 κ ht ht1 hs2 hα1 x y).trans ?_
    rw [div_eq_mul_inv]
    have := mul_nonneg (by linarith : 0 ≤ cNine S κ) (inv_pos.mpr ht).le
    split_ifs
    · simp only [cNine]; nlinarith [mul_nonneg hκ hT]
    · linarith
  · simp only [encD, fromBlocks_apply₂₂, one_apply]
    split_ifs <;> linarith

/-- Section 5: the column sums of `D̂` are at most `C₁₀ / t`. -/
theorem encD_colSum_le {Xb : Matrix (Fin n) (Fin n) ℝ} (hX1 : ∀ a, Xb a a ≤ 1) {t α' s : ℝ}
    (κ : ℕ) (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hns : n * s ≤ 1) (hs2 : 2 * s ^ 2 ≤ 1)
    (hα1 : α' ≤ S.α + 1) (j : Idx n S.m) :
    colSum (encD S n Xb t α' s κ) j ≤ cTen S κ / t := by
  have hT := colTot_nonneg S
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h1t : 1 ≤ t⁻¹ := one_le_inv_iff₀.mpr ⟨ht, ht1⟩
  have hS := S.α_pos
  have hm : (3 : ℝ) ≤ S.m := by exact_mod_cast S.three_le
  rw [div_eq_mul_inv]
  rcases j with ⟨b, j⟩ | w
  · simp only [colSum, Fintype.sum_sum_type, encD, fromBlocks_apply₁₁, fromBlocks_apply₂₁,
      of_apply]
    have h1 : ∑ x : Fin n × Fin S.m, (if x.1 = b then S.D x.2 j
          else if x.2 = S.p ∧ j = S.p then s else 0) ≤ colTot S + 1 := by
      calc ∑ x : Fin n × Fin S.m, (if x.1 = b then S.D x.2 j
            else if x.2 = S.p ∧ j = S.p then s else 0)
          ≤ ∑ x : Fin n × Fin S.m, ((if x.1 = b then S.D x.2 j else 0) +
              if x.2 = S.p then s else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have := D_nonneg S x.2 j
            split_ifs <;> first | linarith | (exfalso; tauto)
        _ = ∑ z, S.D z j + n * s := by
            rw [Fintype.sum_prod_type]
            simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
        _ ≤ colTot S + 1 := by
            have := col_le_colTot S j
            simp only [Seed.D, of_apply] at *
            linarith
    have h2 : ∑ x : Fin n × Fin S.m, encR S n Xb t α' s κ x (b, j) ≤
        S.m * (S.α + 2 + κ * colTot S * t⁻¹) := by
      calc ∑ x : Fin n × Fin S.m, encR S n Xb t α' s κ x (b, j)
          ≤ ∑ x : Fin n × Fin S.m, (if x.1 = b then S.α + 2 + κ * colTot S * t⁻¹ else 0) :=
            Finset.sum_le_sum fun x _ => encR_le S hX1 κ ht ht1 hs2 hα1 x (b, j)
        _ = S.m * (S.α + 2 + κ * colTot S * t⁻¹) := by
            rw [Fintype.sum_prod_type,
              Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
            simp; ring
    calc _ ≤ colTot S + 1 + S.m * (S.α + 2 + κ * colTot S * t⁻¹) := add_le_add h1 h2
      _ ≤ cTen S κ * t⁻¹ := by
          have e : cTen S κ * t⁻¹ - (colTot S + 1 + S.m * (S.α + 2 + κ * colTot S * t⁻¹)) =
              (colTot S + 1 + S.m * (S.α + 2)) * (t⁻¹ - 1) := by simp only [cTen]; ring
          have : 0 ≤ (colTot S + 1 + S.m * (S.α + 2)) * (t⁻¹ - 1) :=
            mul_nonneg (by nlinarith) (by linarith)
          linarith
  · simp only [colSum, Fintype.sum_sum_type, encD, fromBlocks_apply₁₂, fromBlocks_apply₂₂,
      one_apply, Matrix.zero_apply, Finset.sum_const_zero, zero_add, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_ite_eq']
    have : 1 ≤ cTen S κ := by
      simp only [cTen]
      nlinarith [mul_nonneg hκ hT, mul_nonneg (mul_nonneg hκ hT) (by linarith : (0:ℝ) ≤ S.m)]
    nlinarith

/-- Section 5: `M₀ ≤ C₁₁ / t³` and `4 (ν + ε) M₀ ≤ t²`, in the form `Ñ ≤ t²` needed for the
lower bound (here with `M_ij = 2 c_i D̂_ij + 4 f_j` and the factor `(1 - ε)²`). -/
theorem noise_small {Xb : Matrix (Fin n) (Fin n) ℝ} (hX1 : ∀ a, Xb a a ≤ 1) {t α' s ν ε C : ℝ}
    (κ : ℕ) (hK : 2 * (S.m + 1) * cNine S κ + 8 * (S.m + 1) * cTen S κ ≤ C)
    (ht : 0 < t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hns : n * s ≤ 1)
    (hs2 : 2 * s ^ 2 ≤ 1) (hα1 : α' ≤ S.α + 1) (g : Idx n S.m → ℝ) (hg : ∀ j, 0 < g j)
    (hcg : ∀ j, 1 / 2 ≤ colSum (encA S n t s) j * g j ^ 2)
    (hDn : ∀ x y, 0 ≤ encD S n Xb t α' s κ x y) (hν : 0 ≤ ν) (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2)
    (hνε : (ν + ε) * (8 * C) ≤ 2 * t ^ 5) (i j : Idx n S.m) :
    (ν + ε) * (2 * colSum (encA S n t s) i * encD S n Xb t α' s κ i j +
      4 * fVec (encD S n Xb t α' s κ) g j) ≤ (1 - ε) ^ 2 * t ^ 2 := by
  have hT := colTot_nonneg S
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hS := S.α_pos
  have hm : (3 : ℝ) ≤ S.m := by exact_mod_cast S.three_le
  have hC9 : 0 ≤ cNine S κ := by simp only [cNine]; nlinarith [mul_nonneg hκ hT]
  have hC10 : 0 ≤ cTen S κ := by
    simp only [cTen]; nlinarith [mul_nonneg hκ hT, mul_nonneg (mul_nonneg hκ hT) (by linarith :
      (0 : ℝ) ≤ S.m)]
  have hcA : ∀ i, colSum (encA S n t s) i ≤ (S.m + 1) / t := fun i =>
    encA_colSum_le S ht ht1 hs hns i
  have hcA0 : ∀ i, 0 ≤ colSum (encA S n t s) i := fun i => by
    have h1 := hcg i
    have h2 : 0 < g i ^ 2 := pow_pos (hg i) 2
    by_contra h
    push_neg at h
    nlinarith
  have hgi : ∀ i, (g i)⁻¹ ^ 2 ≤ 2 * colSum (encA S n t s) i := fun i => by
    have h2 : 0 < g i ^ 2 := pow_pos (hg i) 2
    rw [inv_pow, inv_le_iff_one_le_mul₀ h2]
    nlinarith [hcg i]
  have hDle : encD S n Xb t α' s κ i j ≤ cNine S κ / t :=
    encD_le S hX1 κ ht ht1 hs hs1 hs2 hα1 i j
  have hf : fVec (encD S n Xb t α' s κ) g j ≤ 2 * ((S.m + 1) / t) * (cTen S κ / t) := by
    calc fVec (encD S n Xb t α' s κ) g j
        ≤ ∑ x, 2 * ((S.m + 1) / t) * encD S n Xb t α' s κ x j := by
          refine Finset.sum_le_sum fun x _ => ?_
          exact mul_le_mul_of_nonneg_right ((hgi x).trans (by linarith [hcA x])) (hDn x j)
      _ = 2 * ((S.m + 1) / t) * colSum (encD S n Xb t α' s κ) j := by
          rw [colSum, Finset.mul_sum]
      _ ≤ 2 * ((S.m + 1) / t) * (cTen S κ / t) :=
          mul_le_mul_of_nonneg_left (encD_colSum_le S hX1 κ ht ht1 hs hns hs2 hα1 j)
            (by positivity)
  have hB : 2 * colSum (encA S n t s) i * encD S n Xb t α' s κ i j +
      4 * fVec (encD S n Xb t α' s κ) g j ≤ C / t ^ 2 := by
    have h1 : colSum (encA S n t s) i * encD S n Xb t α' s κ i j ≤
        ((S.m + 1) / t) * (cNine S κ / t) :=
      mul_le_mul (hcA i) hDle (hDn i j) (by positivity)
    have h2 : C / t ^ 2 = C * (t⁻¹ * t⁻¹) := by rw [div_eq_mul_inv, sq, mul_inv]
    have h3 : ((S.m + 1) / t) * (cNine S κ / t) = (S.m + 1) * cNine S κ * (t⁻¹ * t⁻¹) := by
      simp only [div_eq_mul_inv]; ring
    have h4 : 2 * ((S.m + 1) / t) * (cTen S κ / t) = 2 * (S.m + 1) * cTen S κ * (t⁻¹ * t⁻¹) := by
      simp only [div_eq_mul_inv]; ring
    have h5 : 0 ≤ t⁻¹ * t⁻¹ := by positivity
    rw [h2]
    rw [h3] at h1; rw [h4] at hf
    nlinarith [mul_le_mul_of_nonneg_right hK h5]
  have hB0 : 0 ≤ 2 * colSum (encA S n t s) i * encD S n Xb t α' s κ i j +
      4 * fVec (encD S n Xb t α' s κ) g j := by
    have : 0 ≤ fVec (encD S n Xb t α' s κ) g j :=
      Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hDn x j)
    have := mul_nonneg (hcA0 i) (hDn i j)
    linarith
  have hC0 : 0 ≤ C := le_trans (by positivity) hK
  have ht2 : 0 < t ^ 2 := by positivity
  calc (ν + ε) * (2 * colSum (encA S n t s) i * encD S n Xb t α' s κ i j +
        4 * fVec (encD S n Xb t α' s κ) g j) ≤ (ν + ε) * (C / t ^ 2) :=
        mul_le_mul_of_nonneg_left hB (by linarith)
    _ ≤ (1 - ε) ^ 2 * t ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ ht2]
        have h5 : t ^ 5 ≤ t ^ 4 := pow_le_pow_of_le_one ht.le ht1 (by norm_num)
        have h6 : (1 : ℝ) / 4 ≤ (1 - ε) ^ 2 := by nlinarith
        have h7 : 0 ≤ t ^ 4 := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h6 h7]

end FactorWidthTwoPptChannelCompositions.Encode
