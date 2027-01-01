/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.Block
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Facts about the seed

Sections 2.5–2.7 of the written proof, through the properties collected in `Seed`: the
exponents vanish on the diagonal, the formula `P_uu(t) = col_u` (Section 2.6), Lemma 2.6(a)
(for `0 < t ≤ 1`, `coef_uv t^{h_uv} ≤ P_uv(t) ≤ col_v t^{h_uv}`, with `coef_uv` replaced by one
term `|E_zv|`),
Lemma 2.6(b) in the form used later, the bound `V_δ ⪰ E` (Section 2.6), a margin `c_E` of `E` at
the coordinate `p` and the natural number `κ` of Section 3.1. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable (S : Seed)

/-- The sum `∑_u col_u` of all column sums of `D = |E|`; it bounds every `col_u`. -/
noncomputable def colTot : ℝ := ∑ u, ∑ z, |(S.E z u : ℝ)|

/-- Each column sum of `|E|` is at most `colTot`, used for the bounds of Section 5. -/
theorem col_le_colTot (u : Fin S.m) : ∑ z, |(S.E z u : ℝ)| ≤ colTot S :=
  Finset.single_le_sum (f := fun u => ∑ z, |(S.E z u : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ u)

/-- Nonnegativity of `colTot`, used for the constants of Section 5. -/
theorem colTot_nonneg : 0 ≤ colTot S :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Each entry `|E_zv|` is at most `colTot` (Section 5). -/
theorem D_le_colTot (u z : Fin S.m) : S.D u z ≤ colTot S := by
  refine le_trans ?_ (col_le_colTot S z)
  exact Finset.single_le_sum (f := fun u => |(S.E u z : ℝ)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ u)

/-- Lemma 2.5: the population of the inner seed triple is nonnegative. -/
theorem D_nonneg (u z : Fin S.m) : 0 ≤ S.D u z := abs_nonneg _

/-- Positive definiteness of `E` gives positive diagonal entries (Lemma 2.6(a)). -/
theorem E_diag_pos (u : Fin S.m) : 0 < (S.E u u : ℝ) := by
  simpa using S.E_posDef.diag_pos (i := u)

/-- The diagonal entries of `E` are nonzero (Lemma 2.6(a)). -/
theorem E_diag_ne (u : Fin S.m) : S.E u u ≠ 0 := by
  have := E_diag_pos S u
  intro h; rw [h] at this; simp at this

/-- The exponent table vanishes on the diagonal (Lemma 2.6(a)). -/
theorem a_self (u : Fin S.m) : S.a u u = 0 := by
  have := S.a_anti u u; omega

/-- Section 2.5: `a_uz = 0` whenever `E_zu ≠ 0`. -/
theorem a_eq_zero' (u z : Fin S.m) (h : S.E z u ≠ 0) : S.a u z = 0 :=
  S.a_eq_zero u z (by rwa [S.E_symm] at h)

/-- Section 2.6: the diagonal of `P(t)` is `col`. -/
theorem P_diag (t : ℝ) (u : Fin S.m) : S.P t u u = ∑ z, |(S.E z u : ℝ)| := by
  simp only [Seed.P, mul_apply, Seed.At, Seed.D, of_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : S.E z u = 0
  · simp [h]
  · rw [a_eq_zero' S u z h, zpow_zero, one_mul]

/-- Lemma 2.6(a): `P(t)` is entrywise nonnegative. -/
theorem P_nonneg {t : ℝ} (ht : 0 < t) (u v : Fin S.m) : 0 ≤ S.P t u v := by
  simp only [Seed.P, mul_apply, Seed.At, Seed.D, of_apply]
  exact Finset.sum_nonneg fun z _ => mul_nonneg (zpow_pos ht _).le (abs_nonneg _)

/-- Lemma 2.6(a) of the written proof, upper bound. -/
theorem P_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (u v : Fin S.m) :
    S.P t u v ≤ (∑ z, |(S.E z v : ℝ)|) * t ^ S.h u v := by
  simp only [Seed.P, mul_apply, Seed.At, Seed.D, of_apply, Finset.sum_mul]
  refine Finset.sum_le_sum fun z _ => ?_
  by_cases h : S.E z v = 0
  · simp [h]
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ ht ht1 (S.h_le u v z h))
      (abs_nonneg _)

/-- Lemma 2.6(a) of the written proof, lower bound (one term `|E_zv|` of `coef_uv`). -/
theorem P_ge {t : ℝ} (ht : 0 < t) (u v : Fin S.m) :
    ∃ z, S.E z v ≠ 0 ∧ |(S.E z v : ℝ)| * t ^ S.h u v ≤ S.P t u v := by
  obtain ⟨z, hz, ha⟩ := S.h_attained u v
  refine ⟨z, hz, ?_⟩
  simp only [Seed.P, mul_apply, Seed.At, Seed.D, of_apply]
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun z => t ^ S.a u z * |(S.E z v : ℝ)|)
    (fun z _ => mul_nonneg (zpow_pos ht _).le (abs_nonneg _)) (Finset.mem_univ z))
  simp only [ha]; ring

/-- Lemma 2.6(b) of the written proof: `h_uv ∈ {-1, 0, 1}`. -/
theorem h_abs (u v : Fin S.m) : |S.h u v| ≤ 1 := by
  obtain ⟨z, _, ha⟩ := S.h_attained u v
  rw [← ha]; exact S.a_abs u z

/-- `h_up ≤ a_up` (take `z = p` in the minimum), used in bound (3) of Lemma 3.3. -/
theorem h_le_a (u v : Fin S.m) : S.h u v ≤ S.a u v :=
  S.h_le u v v (E_diag_ne S v)

/-- Lemma 2.6(b) of the written proof: `h_uv ≤ 0` when `D_uv ≠ 0`. -/
theorem h_nonpos (u v : Fin S.m) (h : S.E u v ≠ 0) : S.h u v ≤ 0 := by
  have := S.h_le u v u h
  rwa [a_self] at this

/-- Section 2.6: `V_δ - E` is diagonally dominant, so `V_δ ⪰ E`. -/
theorem seedV_sub_E_posSemidef :
    (seedV S.E S.δ - S.E.map ((↑) : ℚ → ℝ)).PosSemidef := by
  set Z := seedV S.E S.δ - S.E.map ((↑) : ℚ → ℝ) with hZ
  have hδ0 : (0 : ℝ) < S.δ := by exact_mod_cast S.δ_pos
  have hδ1 : (S.δ : ℝ) < 1 := by exact_mod_cast S.δ_lt_one
  have hEs : ∀ u v, (S.E v u : ℝ) = S.E u v := fun u v => by rw [S.E_symm]
  have hZo : ∀ u v, u ≠ v → Z u v = (1 - 2 * S.δ) * S.E u v := fun u v h => by
    simp only [hZ, Matrix.sub_apply, seedV, of_apply, if_neg h, map_apply]; ring
  have hZd : ∀ u, Z u u = ∑ z, |(S.E z u : ℝ)| - S.E u u := fun u => by
    simp [hZ, seedV]
  refine GFW.posSemidef (k := 2) (sdd_mem_GFW Z (fun u v => ?_) (fun u => ?_))
  · by_cases h : u = v
    · subst h; rfl
    · rw [hZo u v h, hZo v u (Ne.symm h), hEs]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hZd u]
    have hpos := E_diag_pos S u
    have hcol : ∑ z, |(S.E z u : ℝ)| = S.E u u + ∑ z ∈ Finset.univ.erase u, |(S.E u z : ℝ)| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), abs_of_pos hpos]
      congr 1
      exact Finset.sum_congr rfl fun z _ => by rw [hEs]
    have h2 : ∑ z ∈ Finset.univ.erase u, |Z u z| ≤
        ∑ z ∈ Finset.univ.erase u, |(S.E u z : ℝ)| := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [hZo u z (Ne.symm (Finset.ne_of_mem_erase hz)), abs_mul]
      have : |1 - 2 * (S.δ : ℝ)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      nlinarith [abs_nonneg ((S.E u z : ℝ))]
    have h3 : 0 ≤ ∑ z ∈ Finset.univ.erase u, |(S.E u z : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [hcol]
    have h4 : |S.E u u + ∑ z ∈ Finset.univ.erase u, |(S.E u z : ℝ)| - S.E u u| =
        ∑ z ∈ Finset.univ.erase u, |(S.E u z : ℝ)| := by
      rw [add_sub_cancel_left, abs_of_nonneg h3]
    rw [h4]
    linarith

/-- The margin `c_E` of Section 3.1 at the coordinate `p`: `c_E x_p² ≤ xᵀ E x`. -/
theorem exists_cE : ∃ c : ℝ, 0 < c ∧
    ∀ x : Fin S.m → ℝ, c * x S.p ^ 2 ≤ x ⬝ᵥ S.E.map ((↑) : ℚ → ℝ) *ᵥ x :=
  exists_quad_margin _ S.E_posDef S.p

/-- The natural number `κ` of Section 3.1: `q_max ≤ κ |E_zv|` for every nonzero `E_zv`, with
`q_max = colTot + α + 1`. -/
theorem exists_kappa : ∃ κ : ℕ, ∀ z v, S.E z v ≠ 0 →
    colTot S + S.α + 1 ≤ κ * |(S.E z v : ℝ)| := by
  refine ⟨∑ z, ∑ v, ⌈(colTot S + S.α + 1) / |(S.E z v : ℝ)|⌉₊, fun z v h => ?_⟩
  have hpos : 0 < |(S.E z v : ℝ)| := abs_pos.mpr (by exact_mod_cast h)
  have h1 : (colTot S + S.α + 1) / |(S.E z v : ℝ)| ≤ ⌈(colTot S + S.α + 1) / |(S.E z v : ℝ)|⌉₊ :=
    Nat.le_ceil _
  have h2 : (⌈(colTot S + S.α + 1) / |(S.E z v : ℝ)|⌉₊ : ℝ) ≤
      ((∑ z, ∑ v, ⌈(colTot S + S.α + 1) / |(S.E z v : ℝ)|⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (f := fun v => ⌈(colTot S + S.α + 1) /
      |(S.E z v : ℝ)|⌉₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)).trans
      (Finset.single_le_sum (f := fun z => ∑ v, ⌈(colTot S + S.α + 1) /
      |(S.E z v : ℝ)|⌉₊) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z))
  rw [div_le_iff₀ hpos] at h1
  nlinarith

end FactorWidthTwoPptChannelCompositions.Encode
