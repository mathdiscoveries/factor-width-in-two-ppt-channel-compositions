/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.BaseGraph.Girth
public import FactorWidthTwoPptChannelCompositions.BaseGraph.Weights
public import FactorWidthTwoPptChannelCompositions.BaseGraph.Witness

/-! # The base graph

Sections 2.1–2.3 of the written proof, with another graph. The written proof takes an 18-regular
Ramanujan graph `G` and `B = I + S/9`. What the lift needs is less: finitely many oriented edges
`(src e, tgt e)` on `Fin n₀`, positive rational weights `b v` and `w e` whose form
`∑ v, b v c v² + 2 ∑ e, w e c (src e) c (tgt e)` is positive definite (property (B1)), a real symmetric
`H` with unit diagonal, `H = -99/100` on edges and `cᵀ H c ≥ 0` for every `c` supported on at most
`12` vertices (property (B2)), and `∑ v, b v < 2 (2 · 99/100 - 1) ∑ e, w e` (property (B3)).

The edges come from `exists_edges` (Erdős's deletion method), the weights from
`exists_rat_weights`, and `H` is the matrix `witness` of Lemma 2.2 with `α = 99/100` and a radius `R`
that makes its margin nonnegative. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix

/-- Section 2.3 of the written proof: a base graph with weights and a witness that satisfy (B1),
(B2) and (B3). -/
theorem exists_baseGraph :
    ∃ (n₀ : ℕ) (Ed : Type) (_ : Fintype Ed) (_ : Nonempty Ed) (src tgt : Ed → Fin n₀)
      (b : Fin n₀ → ℚ) (w : Ed → ℚ) (H : Matrix (Fin n₀) (Fin n₀) ℝ),
      (∀ e e', src e = src e' → tgt e = tgt e' → e = e') ∧ (∀ v, 0 < b v) ∧ (∀ e, 0 < w e) ∧
      ∑ v, (b v : ℝ) < 2 * (2 * (99 / 100) - 1) * ∑ e, (w e : ℝ) ∧
      (∀ c : Fin n₀ → ℝ, c ≠ 0 →
        0 < ∑ v, (b v : ℝ) * c v ^ 2 + 2 * ∑ e, (w e : ℝ) * (c (src e) * c (tgt e))) ∧
      (∀ u v, H v u = H u v) ∧ (∀ v, H v v = 1) ∧ (∀ e, H (src e) (tgt e) = -(99 / 100)) ∧
      ∀ (S : Finset (Fin n₀)) (c : Fin n₀ → ℝ), S.card ≤ 12 → (∀ v ∉ S, c v = 0) →
        0 ≤ c ⬝ᵥ H *ᵥ c := by
  -- the radius of the witness
  obtain ⟨R, hR⟩ : ∃ R : ℕ, (((12 : ℕ) : ℝ) - 1) * (99 / 100 : ℝ) ^ (R + 1) *
      (2 + 2 * (99 / 100 : ℝ) ^ 2 * (12 : ℕ)) ≤ 1 - (99 / 100 : ℝ) ^ 2 := by
    obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 100000 by norm_num)
      (show (99 / 100 : ℝ) < 1 by norm_num)
    refine ⟨R, ?_⟩
    have h1 : (99 / 100 : ℝ) ^ (R + 1) ≤ 1 / 100000 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ R)).trans hR.le
    norm_num at h1 ⊢
    linarith
  have hR1 : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · subst h; norm_num at hR
    · exact h
  obtain ⟨n₀, Ed, _, _, src, tgt, -, hne, hinj, hcut, hg⟩ :=
    BaseGraph.exists_edges (4 * ((12 - 1) * R)) (c := 1 / 36) (by norm_num) (by norm_num)
  obtain ⟨b, w, hb, hw, hsum, hform⟩ := BaseGraph.exists_rat_weights src tgt hne hcut
  refine ⟨n₀, Ed, inferInstance, inferInstance, src, tgt, b, w,
    BaseGraph.witness (BaseGraph.edgeGraph src tgt) (99 / 100) R, hinj, hb, hw, ?_, hform,
    fun u v => BaseGraph.witness_symm _ _ _ u v, fun v => BaseGraph.witness_self _ _ _ v,
    fun e => BaseGraph.witness_adj _ _ hR1 ⟨hne e, e, Or.inl ⟨rfl, rfl⟩⟩, fun S c hS hc => ?_⟩
  · norm_num at hsum ⊢
    exact hsum
  · have h := BaseGraph.quad_witness_nonneg (BaseGraph.edgeGraph src tgt) (α := 99 / 100) (R := R)
      (s := 12) (by norm_num) (by norm_num) hg hR le_rfl S hS c hc
    have e : c ⬝ᵥ BaseGraph.witness (BaseGraph.edgeGraph src tgt) (99 / 100) R *ᵥ c =
        ∑ u, ∑ v, c u * BaseGraph.witness (BaseGraph.edgeGraph src tgt) (99 / 100) R u v * c v := by
      simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
    rw [e]
    exact h

end FactorWidthTwoPptChannelCompositions
