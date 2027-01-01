/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encoding.Extract
public import FactorWidthTwoPptChannelCompositions.Encode.Assemble
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The encoding with its constants

Sections 3.1–3.4 and the seed constants of Section 5 of the written proof: there are a rational
`c₀ > 0` with `c₀² ≤ α` (so `s = c₀ / n`), a natural number `κ`, positive natural numbers
`C₁₁, C₁₃` and a real `C₆ ≥ 0` such that for every `n ≥ 1`, every real positive semidefinite `X̄`
with diagonal at most `1`, every `τ > 0` with `τ C₁₃ ≤ 1` (`t = τ^(2m+1)`), every
`α' ∈ [α, α + t²]`, all `ν ≥ 0` and `ε > 0` with `8 C₁₁ ν ≤ t⁵` and `8 C₁₁ ε ≤ t⁵`, and all
positive diagonal filters `g, g'` with `1 - ν ≤ colSum(Â)_j g_j² ≤ 1` and
`1 - ν ≤ fVec(D̂, g)_j g'_j² ≤ 1` for every `j`, the two channel triples have the properties
`EncodingProps` with error `C₆ n⁴ τ`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix

/-- Lemmas 3.1–3.4 of the written proof and the constants of Section 5. -/
theorem encode_constants (S : Seed) :
    ∃ (c₀ : ℚ) (κ C₁₁ C₁₃ : ℕ) (C₆ : ℝ), 0 < c₀ ∧ 0 < C₁₁ ∧ 0 < C₁₃ ∧ 0 ≤ C₆ ∧ (c₀ : ℝ) ^ 2 ≤ S.α ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (Xb : Matrix (Fin n) (Fin n) ℝ), Xb.PosSemidef → (∀ a, Xb a a ≤ 1) →
    ∀ τ : ℝ, 0 < τ → τ * C₁₃ ≤ 1 →
    ∀ α' : ℝ, S.α ≤ α' → α' ≤ S.α + (τ ^ (2 * S.m + 1)) ^ 2 →
    ∀ (ν ε : ℝ) (g g' : Idx n S.m → ℝ), 0 ≤ ν → ν * (8 * C₁₁) ≤ (τ ^ (2 * S.m + 1)) ^ 5 →
    0 < ε → ε * (8 * C₁₁) ≤ (τ ^ (2 * S.m + 1)) ^ 5 → (∀ j, 0 < g j) → (∀ j, 0 < g' j) →
    (∀ j, 1 - ν ≤ colSum (encA S n (τ ^ (2 * S.m + 1)) (c₀ / n)) j * g j ^ 2 ∧
      colSum (encA S n (τ ^ (2 * S.m + 1)) (c₀ / n)) j * g j ^ 2 ≤ 1) →
    (∀ j, 1 - ν ≤ fVec (encD S n Xb (τ ^ (2 * S.m + 1)) α' (c₀ / n) κ) g j * g' j ^ 2 ∧
      fVec (encD S n Xb (τ ^ (2 * S.m + 1)) α' (c₀ / n) κ) g j * g' j ^ 2 ≤ 1) →
    EncodingProps S.m n Xb (C₆ * n ^ 4 * τ)
      (finalOuter S n (τ ^ (2 * S.m + 1)) (c₀ / n) g ε)
      (finalInner S n Xb (τ ^ (2 * S.m + 1)) α' (c₀ / n) κ g g' ε) := by
  classical
  obtain ⟨cE, hcE, hc⟩ := Encode.exists_cE S
  obtain ⟨κ, hκ⟩ := Encode.exists_kappa S
  have hδ : (0 : ℝ) < S.δ := by exact_mod_cast S.δ_pos
  have hα := S.α_pos
  have hmin : (0 : ℝ) < min (min (S.δ : ℝ) cE) (min (1 / 2) S.α) :=
    lt_min (lt_min hδ hcE) (lt_min (by norm_num) hα)
  obtain ⟨c₀, hc₀, hc₀m⟩ := exists_rat_btwn hmin
  have hc₀δ : (c₀ : ℝ) ≤ S.δ := by
    have := min_le_left (min (S.δ : ℝ) cE) (min (1 / 2) S.α)
    have := min_le_left (S.δ : ℝ) cE; linarith
  have hc₀E : (c₀ : ℝ) ≤ cE := by
    have := min_le_left (min (S.δ : ℝ) cE) (min (1 / 2) S.α)
    have := min_le_right (S.δ : ℝ) cE; linarith
  have hc₀h : (c₀ : ℝ) ≤ 1 / 2 := by
    have := min_le_right (min (S.δ : ℝ) cE) (min (1 / 2) S.α)
    have := min_le_left (1 / 2 : ℝ) S.α; linarith
  have hc₀α : (c₀ : ℝ) ≤ S.α := by
    have := min_le_right (min (S.δ : ℝ) cE) (min (1 / 2) S.α)
    have := min_le_right (1 / 2 : ℝ) S.α; linarith
  have hc₀sq : (c₀ : ℝ) ^ 2 ≤ c₀ / 2 := by nlinarith
  obtain ⟨τ₀, C₅, hτ₀, hC₅, hext⟩ := extraction S (Encode.cZero S κ) (Encode.one_le_cZero S κ)
  set K : ℝ := 2 * (S.m + 1) * Encode.cNine S κ + 8 * (S.m + 1) * Encode.cTen S κ with hKdef
  refine ⟨c₀, κ, ⌈K⌉₊ + 1, ⌈1 / τ₀⌉₊ + 2, C₅ / (c₀ : ℝ) ^ 2, Rat.cast_pos.mp hc₀,
    Nat.succ_pos _, Nat.succ_pos _, by positivity, by linarith, ?_⟩
  intro n hn Xb hX hX1 τ hτ hτC α' hα' hα'2 ν ε g g' hν hν8 hε hε8 hg hg' hcg hfg
  have hK : K ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil K]
  have hC1 : (1 : ℝ) ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg ⌈K⌉₊ : (0 : ℝ) ≤ _)]
  have hC13 : 1 / τ₀ + 2 ≤ ((⌈1 / τ₀⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (1 / τ₀)]
  have hτ₀' : τ ≤ τ₀ := by
    have h1 : τ * (1 / τ₀) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hC13 hτ.le
      nlinarith
    rw [mul_one_div, div_le_one hτ₀] at h1
    exact h1
  have hτh : τ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hC13 hτ.le
    have : 0 ≤ τ * (1 / τ₀) := by positivity
    nlinarith
  set t := τ ^ (2 * S.m + 1) with htdef
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ hτ.le (by linarith)
  have ht5 : t ^ 5 ≤ 1 := pow_le_one₀ ht.le ht1
  have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ ht.le ht1
  have hα1 : α' ≤ S.α + 1 := by linarith
  have hν2 : ν ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hC1 hν
    linarith
  have hε2 : ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hC1 hε.le
    linarith
  have hnpos : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set s : ℝ := (c₀ : ℝ) / n with hsdef
  have hs : 0 ≤ s := by positivity
  have hns : (n : ℝ) * s = c₀ := by rw [hsdef]; field_simp
  have hsc : s ≤ c₀ := div_le_self (by positivity) hnpos
  have hn1 : ((n : ℝ) - 1) * s ≤ c₀ := by nlinarith
  have hsq : ((n : ℝ) - 1) * s ^ 2 ≤ (c₀ : ℝ) ^ 2 := by
    have : ((n : ℝ) - 1) * s ^ 2 = (((n : ℝ) - 1) * s) * s := by ring
    rw [this, sq (c₀ : ℝ)]
    exact mul_le_mul hn1 hsc hs hc₀.le
  have hs2 : 2 * s ^ 2 ≤ s := by
    have := mul_le_mul_of_nonneg_left (hsc.trans hc₀h) hs
    rw [sq]; linarith
  have hs1 : s ≤ 1 := by linarith
  have hDn : ∀ x y, 0 ≤ encD S n Xb t α' s κ x y :=
    (Encode.encInner_ppt S hX hX1 κ ht hs (by linarith) hc (by linarith) (by linarith)).2.2.1
  have hsmall := Encode.noise_small S hX1 κ hK ht ht1 hs hs1 (by linarith) (by linarith) hα1 g
    hg (fun j => by linarith [(hcg j).1]) hDn hν hε.le hε2 (by linarith)
  refine Encode.encodingProps_of S hn hX hX1 κ g g' ht ht1 hα' hα1 hs (by linarith)
    (by linarith) (by linarith) (by linarith) hs2 hs1 hc hκ hν hν2 hε hε2 hg hg' hcg hfg
    hsmall ?_
  intro k hk r x y hr hsupp h1 h2 h3 h4 h5
  obtain ⟨Xh, hXh, hXb⟩ := hext n hn Xb hX hX1 c₀ hc₀ hc₀h k hk τ hτ hτ₀' α' hα' hα'2 r x y
    hr hsupp h1 h2 h3 h4 h5
  refine ⟨Xh, hXh, fun a b => (hXb a b).trans (le_of_eq ?_)⟩
  ring

end FactorWidthTwoPptChannelCompositions
