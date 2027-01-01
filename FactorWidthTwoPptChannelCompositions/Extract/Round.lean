/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Seed.Data
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! # Rounding real potentials to integer potentials

This file replaces Lemma 1.6 of the written proof in the claims of Lemma 3.3. `round_exists`:
if real numbers `ℓ u` (`u` in a finite set `T`) satisfy `h u v - ε ≤ ℓ u - ℓ v` for distinct
`u, v ∈ T`, with integers `h u v` and `ε |T| < 1`, then there are integers `q u` with
`h u v ≤ q u - q v`. `admissible_of_products`: if reals `X u ≥ 0` and `Y u` satisfy
`τ² ≤ X u Y u` on `T ⊆ Fin m` and `X u Y v ≤ C t ^ h u v` for distinct `u, v ∈ T`, where
`t = τ ^ (2 m + 1)`, `τ > 0`, `C ≥ 1` and `C ^ m τ < 1`, then `T` is admissible for `h`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Extract

/-- The pigeonhole step of the rounding lemma `round_exists`, which replaces Lemma 1.6 in the
proof of Lemma 3.3. -/
theorem exists_shift {α : Type*} (T : Finset α) (ℓ : α → ℝ) (ε : ℝ)
    (hε : ε * T.card < 1) : ∃ θ : ℝ, ∀ u ∈ T, Int.fract (ℓ u + θ) < 1 - ε := by
  by_contra H
  push Not at H
  rcases T.eq_empty_or_nonempty with hT | ⟨w₀, hw₀⟩
  · obtain ⟨u, hu, -⟩ := H 0
    simp [hT] at hu
  choose g hgT hg using H
  set f : α → α := fun w => g (-ℓ w) with hf
  have hfT : ∀ k : ℕ, f^[k] w₀ ∈ T := by
    intro k
    induction k with
    | zero => simpa using hw₀
    | succ k _ => rw [Function.iterate_succ_apply']; exact hgT _
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (f := fun k => f^[k] w₀)
    (by simp) (fun k _ => hfT k)
  simp only [Finset.mem_range] at hi hj
  -- a closed walk of length `p` with `1 ≤ p ≤ |T|`
  have key : ∀ (a b : ℕ), a < b → b < T.card + 1 → f^[a] w₀ = f^[b] w₀ → False := by
    intro a b hab hb heq'
    set w := f^[a] w₀ with hw
    set p := b - a with hp
    have hcyc : f^[p] w = w := by
      rw [hw, ← Function.iterate_add_apply, show p + a = b by omega, ← heq']
    have hp1 : 1 ≤ p := by omega
    have hpT : p ≤ T.card := by omega
    have hwT : ∀ k : ℕ, f^[k] w ∈ T := by
      intro k; rw [hw, ← Function.iterate_add_apply]; exact hfT _
    set d : ℕ → ℝ := fun k => ℓ (f^[k + 1] w) - ℓ (f^[k] w) with hd
    have hdk : ∀ k, 1 - ε ≤ Int.fract (d k) := by
      intro k
      have := hg (-ℓ (f^[k] w))
      simpa [hd, Function.iterate_succ_apply', sub_eq_add_neg, hf] using this
    have hsum : ∑ k ∈ Finset.range p, d k = 0 := by
      rw [Finset.sum_range_sub (fun k => ℓ (f^[k] w)) p, hcyc]
      simp
    set gk : ℕ → ℝ := fun k => 1 - Int.fract (d k) with hgk
    have hg_pos : ∀ k, 0 < gk k := fun k => by
      simp only [hgk]; linarith [Int.fract_lt_one (d k)]
    have hg_le : ∀ k, gk k ≤ ε := fun k => by simp only [hgk]; linarith [hdk k]
    have hε0 : 0 < ε := lt_of_lt_of_le (hg_pos 0) (hg_le 0)
    have hdecomp : ∀ k, d k = ((⌊d k⌋ + 1 : ℤ) : ℝ) - gk k := by
      intro k; simp only [hgk]; push_cast; linarith [Int.floor_add_fract (d k)]
    set N : ℤ := ∑ k ∈ Finset.range p, (⌊d k⌋ + 1) with hN
    have hNg : (N : ℝ) = ∑ k ∈ Finset.range p, gk k := by
      have : ∑ k ∈ Finset.range p, d k =
          ∑ k ∈ Finset.range p, (((⌊d k⌋ + 1 : ℤ) : ℝ) - gk k) :=
        Finset.sum_congr rfl fun k _ => hdecomp k
      rw [hsum, Finset.sum_sub_distrib] at this
      rw [hN]; push_cast at this ⊢; linarith
    have hpos : (0 : ℝ) < N := by
      rw [hNg]
      exact Finset.sum_pos (fun k _ => hg_pos k) ⟨0, by simp; omega⟩
    have hlt : (N : ℝ) < 1 := by
      rw [hNg]
      calc ∑ k ∈ Finset.range p, gk k ≤ ∑ _k ∈ Finset.range p, ε :=
            Finset.sum_le_sum fun k _ => hg_le k
        _ = ε * p := by simp [mul_comm]
        _ ≤ ε * T.card := by gcongr
        _ < 1 := hε
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have h1 : N < 1 := by exact_mod_cast hlt
    omega
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hj heq
  · exact key j i h hi heq.symm

/-- The rounding lemma that replaces Lemma 1.6 in the claims of Lemma 3.3. -/
theorem round_exists {α : Type*} (T : Finset α) (ℓ : α → ℝ) (h : α → α → ℤ) (ε : ℝ)
    (hε : ε * T.card < 1)
    (hl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (h u v : ℝ) - ε ≤ ℓ u - ℓ v) :
    ∃ q : α → ℤ, ∀ u ∈ T, ∀ v ∈ T, u ≠ v → h u v ≤ q u - q v := by
  obtain ⟨θ, hθ⟩ := exists_shift T ℓ ε hε
  refine ⟨fun u => ⌊ℓ u + θ⌋, fun u hu v hv huv => ?_⟩
  have hu' := hθ u hu
  have hv0 := Int.fract_nonneg (ℓ v + θ)
  have e1 := Int.floor_add_fract (ℓ u + θ)
  have e2 := Int.floor_add_fract (ℓ v + θ)
  have := hl u hu v hv huv
  have hlt : ((h u v - 1 : ℤ) : ℝ) < ((⌊ℓ u + θ⌋ - ⌊ℓ v + θ⌋ : ℤ) : ℝ) := by
    push_cast; linarith
  have : h u v - 1 < ⌊ℓ u + θ⌋ - ⌊ℓ v + θ⌋ := by exact_mod_cast hlt
  show h u v ≤ ⌊ℓ u + θ⌋ - ⌊ℓ v + θ⌋
  omega

/-- Claims 1 and 3 in the proof of Lemma 3.3: the multiplied population bounds (1), (3) give
admissibility, through logarithmic potentials and `round_exists` in place of Lemma 1.6. -/
theorem admissible_of_products {m : ℕ} (h : Fin m → Fin m → ℤ) (T : Finset (Fin m))
    (X Y : Fin m → ℝ) (τ C : ℝ) (hτ : 0 < τ) (hC : 1 ≤ C) (hCτ : C ^ m * τ < 1)
    (hX : ∀ u, 0 ≤ X u) (hXY : ∀ u ∈ T, τ ^ 2 ≤ X u * Y u)
    (hb : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → X u * Y v ≤ C * (τ ^ (2 * m + 1)) ^ h u v) :
    Admissible h (T : Set (Fin m)) := by
  have hCm : 1 ≤ C ^ m := one_le_pow₀ hC
  have hτ1 : τ < 1 := by nlinarith
  set L : ℝ := -Real.log τ with hL
  have hL0 : 0 < L := by
    have := Real.log_neg hτ hτ1; linarith
  set lam : ℝ := (2 * m + 1) * L with hlam
  have hlam0 : 0 < lam := by positivity
  have hlogt : Real.log (τ ^ (2 * m + 1)) = -lam := by
    rw [Real.log_pow]; push_cast; rw [hlam, hL]; ring
  have hXpos : ∀ u ∈ T, 0 < X u := by
    intro u hu
    rcases (hX u).lt_or_eq with h1 | h1
    · exact h1
    · have := hXY u hu; rw [← h1] at this; nlinarith [pow_pos hτ 2]
  set ε : ℝ := (Real.log C + 2 * L) / lam with hεd
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hε0 : 0 ≤ ε := by positivity
  have hεm : ε * m < 1 := by
    have hlog : Real.log (C ^ m * τ) < 0 :=
      Real.log_neg (by positivity) hCτ
    rw [Real.log_mul (by positivity) hτ.ne', Real.log_pow] at hlog
    rw [hεd, div_mul_eq_mul_div, div_lt_one hlam0, hlam]
    nlinarith
  have hcard : (T.card : ℝ) ≤ m := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    exact_mod_cast this
  have hε : ε * T.card < 1 := lt_of_le_of_lt (by gcongr) hεm
  have hl : ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
      (h u v : ℝ) - ε ≤ -Real.log (X u) / lam - -Real.log (X v) / lam := by
    intro u hu v hv huv
    have hXu := hXpos u hu
    have hXv := hXpos v hv
    -- `X u τ² ≤ C t ^ h X v`
    have hmain : X u * τ ^ 2 ≤ C * (τ ^ (2 * m + 1)) ^ h u v * X v := by
      have h1 := hb u hu v hv huv
      have h2 := hXY v hv
      calc X u * τ ^ 2 ≤ X u * (X v * Y v) := by gcongr
        _ = (X u * Y v) * X v := by ring
        _ ≤ C * (τ ^ (2 * m + 1)) ^ h u v * X v := by gcongr
    have hlog := Real.log_le_log (by positivity) hmain
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_zpow, hlogt] at hlog
    have hτL : Real.log τ = -L := by rw [hL]; ring
    rw [hτL] at hlog
    have : -Real.log (X u) / lam - -Real.log (X v) / lam - ((h u v : ℝ) - ε) =
        (Real.log (X v) - Real.log (X u) - h u v * lam + Real.log C + 2 * L) / lam := by
      rw [hεd]; field_simp; ring
    have hnum : 0 ≤ (Real.log (X v) - Real.log (X u) - h u v * lam + Real.log C + 2 * L) / lam := by
      apply div_nonneg _ hlam0.le
      push_cast at hlog
      nlinarith
    linarith
  obtain ⟨q, hq⟩ := round_exists T (fun u => -Real.log (X u) / lam) h ε hε hl
  exact ⟨q, fun u hu v hv huv => hq u hu v hv huv⟩

end Extract
end FactorWidthTwoPptChannelCompositions
