/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Extract.Sums
public import FactorWidthTwoPptChannelCompositions.Cones

/-! # The Gram matrix of the extraction

The last two steps of the proof of Lemma 3.3 of the written proof ("The Gram matrix" and
"Conclusion"), for `k ≥ 1`, `γ > 0` and `D, E ≥ 0`. The cropped atoms are given as block vectors
`Z s a : Fin m → ℂ`. Each atom visits at most `k` blocks (`Z s a ≠ 0` for at most `k` of the `a`),
its supports satisfy the conclusions of Claims 1 and 3, and the Gram sums
`∑ s, Z s a i * conj (Z s b j)` are within `E` of the entries of a real matrix `M` that plays the
main block of `V̂`: its blocks `M_ab` satisfy `(W M_ab W)_pp = γ X̄_ab` for `a ≠ b` and
`Tr(W M_aa) ≤ γ X̄_aa + D`. The vectors `b_s` with `b_{s,a} = (W Z s a)_p` (for atoms visiting at
least two blocks), with a diagonal correction, give `X̂ ∈ FW_k`
within `(C_W² E + D) / γ` of `X̄` in every entry, where `C_W = 1 + ∑ |W_ij|`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Extract

open Matrix

/-- The seed constant `C_W = 1 + ∑_{i,j} |W_ij|`. -/
noncomputable def wNorm (S : Seed) : ℝ := 1 + ∑ i, ∑ j, |S.W i j|

/-- The bound `C_W ≥ 1` used in the conclusion of the proof of Lemma 3.3. -/
theorem one_le_wNorm (S : Seed) : 1 ≤ wNorm S := by
  unfold wNorm
  have : 0 ≤ ∑ i, ∑ j, |S.W i j| := by positivity
  linarith

/-- The final step of Lemma 3.3 of the written proof ("The Gram matrix" and "Conclusion"). -/
theorem gram_step (S : Seed) {n r k : ℕ} (hk : 1 ≤ k) (Xb : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (hγ : 0 < γ) (M : Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ) (D E : ℝ) (hD : 0 ≤ D)
    (hE : 0 ≤ E) (Z : Fin r → Fin n → Fin S.m → ℂ)
    (hsupp : ∀ s, (Finset.univ.filter fun a => Z s a ≠ 0).card ≤ k)
    (hW1 : ∀ s a, Admissible S.h {i | Z s a i ≠ 0})
    (hW4 : ∀ s a b, a ≠ b → Z s b ≠ 0 → Admissible S.h (insert S.p {i | Z s a i ≠ 0}))
    (hclose : ∀ a i b j, ‖∑ s, Z s a i * star (Z s b j) - (M (a, i) (b, j) : ℂ)‖ ≤ E)
    (hoff : ∀ a b, a ≠ b → ∑ i, ∑ j, S.W S.p i * S.W S.p j * M (a, i) (b, j) = γ * Xb a b)
    (hdiag : ∀ a, ∑ i, ∑ j, S.W i j * M (a, j) (a, i) ≤ γ * Xb a a + D) :
    ∃ Xh ∈ FW n k, ∀ a b, |Xh a b - Xb a b| ≤ (wNorm S ^ 2 * E + D) / γ := by
  classical
  set W' : Matrix (Fin S.m) (Fin S.m) ℂ := S.W.map ((↑) : ℝ → ℂ) with hW'
  set CW := wNorm S with hCWd
  have hCW1 : 1 ≤ CW := one_le_wNorm S
  have hsumW : ∑ i, ∑ j, |S.W i j| ≤ CW := by rw [hCWd, wNorm]; linarith
  have hrow : ∑ i, |S.W S.p i| ≤ CW := by
    refine le_trans ?_ hsumW
    exact Finset.single_le_sum (f := fun i => ∑ j, |S.W i j|)
      (fun i _ => by positivity) (Finset.mem_univ S.p)
  -- the atoms of `𝓜` and the vectors `b_s`
  set visits2 : Fin r → Prop := fun s => ∃ a b, a ≠ b ∧ Z s a ≠ 0 ∧ Z s b ≠ 0 with hvis
  set bv : Fin r → Fin n → ℂ := fun s a => if visits2 s then (W' *ᵥ Z s a) S.p else 0 with hbv
  have hbv0 : ∀ s a, Z s a = 0 → bv s a = 0 := by
    intro s a h
    simp [hbv, h]
  have hbk : ∀ s, (Finset.univ.filter fun a => bv s a ≠ 0).card ≤ k := by
    intro s
    refine le_trans (Finset.card_le_card ?_) (hsupp s)
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact fun h => ha (hbv0 s a h)
  set ReG : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun a b => (∑ s, bv s a * star (bv s b)).re with hReG
  have hGmem : ReG ∈ GFW (Fin n) k := re_gram_mem_GFW bv hbk
  refine ⟨(1 / γ) • ReG + diagonal (fun a => max 0 (Xb a a - ReG a a / γ)), ?_, ?_⟩
  · rw [FW_eq_GFW]
    exact GFW_add_mem (GFW_smul_mem hGmem (by positivity))
      (GFW_mono hk (GFW_diagonal _ fun a => le_max_left _ _))
  intro a b
  have hK : 0 ≤ CW ^ 2 * E + D := by positivity
  rcases eq_or_ne a b with rfl | hab
  · -- the diagonal
    have hre : ReG a a = ∑ s, ‖bv s a‖ ^ 2 := by
      simp only [hReG, Matrix.of_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
      norm_cast
    have hle : ∀ s, ‖bv s a‖ ^ 2 ≤ (star (Z s a) ⬝ᵥ (W' *ᵥ Z s a)).re := by
      intro s
      by_cases hs : visits2 s
      · have hb : bv s a = (W' *ᵥ Z s a) S.p := by simp [hbv, hs]
        rw [hb]
        obtain ⟨a₁, a₂, h12, h1, h2⟩ := hs
        by_cases ha1 : a = a₁
        · subst ha1
          exact S.W4 _ (hW4 s a a₂ h12 h2)
        · exact S.W4 _ (hW4 s a a₁ ha1 h1)
      · have hb : bv s a = 0 := by simp [hbv, hs]
        rw [hb, norm_zero]
        simpa using S.W1 _ (hW1 s a)
    have hquad := sum_star_dot_mulVec S.W (fun s => Z s a)
    have happrox := norm_weighted_sum_sub_le (fun i j => S.W i j)
      (fun i j => ∑ s, Z s a j * star (Z s a i)) (fun i j => M (a, j) (a, i)) E
      (fun i j => hclose a j a i)
    have hR : ReG a a - γ * Xb a a ≤ CW ^ 2 * E + D := by
      have h1 : ReG a a ≤ (∑ s, star (Z s a) ⬝ᵥ (W' *ᵥ Z s a)).re := by
        rw [hre, Complex.re_sum]
        exact Finset.sum_le_sum fun s _ => hle s
      rw [hquad] at h1
      have h2 := Complex.re_le_norm (∑ i, ∑ j, (S.W i j : ℂ) * ∑ s, Z s a j * star (Z s a i) -
        ((∑ i, ∑ j, S.W i j * M (a, j) (a, i) : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at h2
      have h3 := hdiag a
      have h4 : (∑ i, ∑ j, |S.W i j|) * E ≤ CW ^ 2 * E := by
        gcongr; nlinarith
      linarith
    have hXh : ((1 / γ) • ReG + diagonal (fun a => max 0 (Xb a a - ReG a a / γ))) a a =
        ReG a a / γ + max 0 (Xb a a - ReG a a / γ) := by
      simp [div_eq_inv_mul]
    rw [hXh]
    have hRγ : ReG a a / γ - Xb a a ≤ (CW ^ 2 * E + D) / γ := by
      rw [div_sub' hγ.ne', div_le_div_iff_of_pos_right hγ]; linarith
    rcases le_total 0 (Xb a a - ReG a a / γ) with h | h
    · rw [max_eq_right h]
      have : ReG a a / γ + (Xb a a - ReG a a / γ) - Xb a a = 0 := by ring
      rw [this, abs_zero]; positivity
    · rw [max_eq_left h, add_zero, abs_of_nonneg (by linarith)]
      exact hRγ
  · -- off the diagonal
    have hG : ∑ s, bv s a * star (bv s b) =
        ∑ s, (W' *ᵥ Z s a) S.p * star ((W' *ᵥ Z s b) S.p) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : visits2 s
      · simp [hbv, hs]
      · have hz : Z s a = 0 ∨ Z s b = 0 := by
          by_contra H
          push Not at H
          exact hs ⟨a, b, hab, H.1, H.2⟩
        have hb : bv s a = 0 := by simp [hbv, hs]
        rw [hb, zero_mul]
        rcases hz with h | h <;> simp [h]
    rw [sum_mulVec_mul_star] at hG
    have happrox := norm_weighted_sum_sub_le (fun i j => S.W S.p i * S.W S.p j)
      (fun i j => ∑ s, Z s a i * star (Z s b j)) (fun i j => M (a, i) (b, j)) E
      (fun i j => hclose a i b j)
    simp only [hoff a b hab] at happrox
    rw [← hG] at happrox
    have hW2 : ∑ i, ∑ j, |S.W S.p i * S.W S.p j| ≤ CW ^ 2 := by
      simp only [abs_mul]
      rw [← Finset.sum_mul_sum, ← sq]
      gcongr
    have h1 : |ReG a b - γ * Xb a b| ≤ CW ^ 2 * E := by
      have := Complex.abs_re_le_norm (∑ s, bv s a * star (bv s b) - ((γ * Xb a b : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      have h5 : (∑ i, ∑ j, |S.W S.p i * S.W S.p j|) * E ≤ CW ^ 2 * E := by gcongr
      simp only [hReG, Matrix.of_apply]
      linarith
    have hXh : ((1 / γ) • ReG + diagonal (fun a => max 0 (Xb a a - ReG a a / γ))) a b =
        ReG a b / γ := by
      simp [diagonal_apply_ne _ hab, div_eq_inv_mul]
    rw [hXh, div_sub' hγ.ne', abs_div, abs_of_pos hγ]
    gcongr
    linarith

end Extract
end FactorWidthTwoPptChannelCompositions
