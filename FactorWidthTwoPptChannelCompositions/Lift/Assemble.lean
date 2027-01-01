/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Lift.Positive
public import FactorWidthTwoPptChannelCompositions.Lift.Transfer
public import FactorWidthTwoPptChannelCompositions.Lift.Fibre

/-! # The pre-seed from oriented edges

Sections 2.4–2.8 of the written proof up to the choice of `δ`, for a nonempty finite family of
oriented edges `Ed` with ends `src e`, `tgt e` in `Fin n₀`, determined by their two ends, with targets
below `2 ^ h`, and for positive rational weights `b v` of the vertices and `w e` of the edges. Let `θ`
be real with `∑ v, b v < 2 (2 θ - 1) ∑ e, w e`, let
`∑ v, b v c v² + 2 ∑ e, w e c (src e) c (tgt e) > 0` for every real `c ≠ 0`, and let `H` be symmetric
with unit diagonal, `H (src e) (tgt e) = -θ`, and `cᵀ H c ≥ 0` for every `c` vanishing outside a set
of at most twelve indices. Then there is a `PreSeed`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift

universe u

open Matrix

/-- Sections 2.4–2.8 of the written proof, before Lemma 2.8, for any family of oriented edges. -/
theorem exists_preSeed_of_edges {n₀ h : ℕ} {Ed : Type u} [Fintype Ed] [Nonempty Ed]
    (src tgt : Ed → Fin n₀) (hinj : ∀ e e', src e = src e' → tgt e = tgt e' → e = e')
    (htgt : ∀ e, (tgt e : ℕ) < 2 ^ h) (b : Fin n₀ → ℚ) (w : Ed → ℚ) (hb : ∀ v, 0 < b v)
    (hwt : ∀ e, 0 < w e) {θ : ℝ} (hsum : ∑ v, (b v : ℝ) < 2 * (2 * θ - 1) * ∑ e, (w e : ℝ))
    (hB : ∀ c : Fin n₀ → ℝ, c ≠ 0 →
      0 < ∑ v, (b v : ℝ) * c v ^ 2 + 2 * ∑ e, (w e : ℝ) * (c (src e) * c (tgt e)))
    (H : Matrix (Fin n₀) (Fin n₀) ℝ) (hHs : ∀ u v, H v u = H u v) (hH1 : ∀ v, H v v = 1)
    (hHe : ∀ e, H (src e) (tgt e) = -θ)
    (hH : ∀ (S : Finset (Fin n₀)) (c : Fin n₀ → ℝ), S.card ≤ 12 → (∀ v ∉ S, c v = 0) →
        0 ≤ c ⬝ᵥ H *ᵥ c) :
    Nonempty PreSeed := by
  classical
  set T := Pt.trackData (h := h) src tgt hinj htgt
  obtain ⟨σ, hσ, hpos⟩ := Pt.exists_posDef (h := h) src tgt b w hB
  have hbr : ∀ v, (0 : ℝ) < b v := fun v => by exact_mod_cast hb v
  have hwr : ∀ e, (0 : ℝ) < w e := fun e => by exact_mod_cast hwt e
  have hσr : (0 : ℝ) < σ := by exact_mod_cast hσ
  have hHe' : ∀ e, H (tgt e) (src e) = -θ := fun e => (hHs _ _).trans (hHe e)
  have hsupp : ∀ x y : Pt n₀ h Ed, Pt.coh src tgt ℚ b w σ x y ≠ 0 ↔ x = y ∨ T.adj x y :=
    fun x y => Pt.coh_ne_zero_iff src tgt b w hb hwt hσ x y
  have hcast : ∀ x y : Pt n₀ h Ed,
      ((Pt.coh src tgt ℚ b w σ x y : ℚ) : ℝ) =
        Pt.coh src tgt ℝ (fun v => (b v : ℝ)) (fun e => (w e : ℝ)) (σ : ℝ) x y := fun x y => by
    rw [← Pt.coh_map_cast]; rfl
  set Q := ∑ x : Pt n₀ h Ed, ∑ y, (if y = x then 0 else
    2 * H (Pt.fib src tgt x) (Pt.fib src tgt y) *
      Pt.coh src tgt ℝ (fun v => (b v : ℝ)) (fun e => (w e : ℝ)) σ y x)
  set M := 2 * (2 * θ - 1) * ∑ e, (w e : ℝ) - ∑ v, (b v : ℝ) with hM
  have hc : 0 < M := sub_pos.mpr hsum
  obtain ⟨δ, hδ0, hδ1⟩ := exists_rat_btwn (show (0 : ℝ) < min 1 (M / (|Q| + 1)) by positivity)
  have hδ1' : (δ : ℝ) < 1 := hδ1.trans_le (min_le_left _ _)
  have hδQ : (δ : ℝ) * (|Q| + 1) < M :=
    (lt_div_iff₀ (by positivity)).mp (hδ1.trans_le (min_le_right _ _))
  have hcardPt : 3 ≤ Fintype.card (Pt n₀ h Ed) := by
    rw [Fintype.card_congr Pt.equivSum]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : 0 < Fintype.card Ed := Fintype.card_pos
    have h2 : 0 < n₀ := (Nat.zero_le _).trans_lt (src (Classical.arbitrary Ed)).isLt
    have : Fintype.card Ed ≤ Fintype.card Ed * (h + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine preSeed_of hcardPt T.expo (fun u z => T.abs_expo_le u z) (fun u z => T.expo_anti u z)
    (Pt.coh src tgt ℚ b w σ) (fun u z => Pt.coh_symm src tgt b w σ u z) hpos
    (fun u z hE => T.expo_eq_zero ((hsupp u z).mp hE)) T.tab
    (fun u v z hE => T.tab_le u ((hsupp z v).mp hE))
    (fun u v => by
      obtain ⟨z, hz, hz'⟩ := T.tab_attained u v
      exact ⟨z, (hsupp z v).mpr hz, hz'⟩)
    δ (by exact_mod_cast hδ0) (by exact_mod_cast hδ1')
    (Matrix.of fun x y => H (Pt.fib src tgt x) (Pt.fib src tgt y))
    (fun u v => by simp only [Matrix.of_apply]; exact hHs _ _) ?_ ?_
  · intro z q hq
    rw [form_comp]
    refine hH _ _ ?_ (fun v hv => fibreSum_eq_zero _ z v hv)
    exact T.card_image_le _ q fun u hu v hv huv =>
      hq u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
  · simp only [hcast, Matrix.of_apply]
    rw [Pt.trace_eq src tgt H hH1 hHe hHe' hbr hwr hσr]
    have : -((δ : ℝ) * Q) ≤ δ * (|Q| + 1) := by
      have h1 : -Q ≤ |Q| := neg_le_abs Q
      have h2 : (0 : ℝ) ≤ δ := hδ0.le
      nlinarith
    linarith

end Lift
end FactorWidthTwoPptChannelCompositions
