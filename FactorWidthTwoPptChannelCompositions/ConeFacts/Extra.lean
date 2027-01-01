/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Cones

/-! # Complex test vectors for factor width, and coherences of sums of atoms

The complex part of Lemma 1.1(c) of the written proof: for a real matrix `T` with `vᵀ T v ≥ 0`
for every real `v` with at most `k` nonzero coordinates, every complex `v` with at most `k`
nonzero coordinates has `Re(v* T v) ≥ 0` (`re_star_dotProduct_mulVec_nonneg`), and
`Im(v* T v) = 0` when `T` is symmetric (`im_star_dotProduct_mulVec_eq_zero`); the real part is
`uᵀ T u + wᵀ T w` for `v = u + i w` (`re_star_dotProduct_mulVec`).

Lemma 1.4(b) of the written proof: for a sum of atoms `a(x_s, y_s)` of width at most `k` with
triple `(A, B, C)`, both coherence matrices `B` and `C` are in `FW_k`
(`coherence_B_mem_GFW_of_atoms`, `coherence_C_mem_GFW_of_atoms`, `GInTCP.coherence_mem_GFW`),
and `|x_{s,u}|² |y_{s,v}|² ≤ A_uv` for every atom `s` and all `u`, `v`
(`atom_population_le_of_atoms`, `GInTCP.exists_atoms_population_le`). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.ConeFacts

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Lemma 1.1(c) of the written proof: the identity `Re(v* T v) = uᵀ T u + wᵀ T w`. -/
theorem re_star_dotProduct_mulVec (T : Matrix ι ι ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ (T.map (↑)) *ᵥ v).re =
      (fun i => (v i).re) ⬝ᵥ T *ᵥ (fun i => (v i).re) +
        (fun i => (v i).im) ⬝ᵥ T *ᵥ (fun i => (v i).im) := by
  simp only [dotProduct, mulVec, Complex.re_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

omit [DecidableEq ι] in
/-- Lemma 1.1(c) of the written proof, complex test vectors. -/
theorem re_star_dotProduct_mulVec_nonneg {k : ℕ} (T : Matrix ι ι ℝ)
    (hT : ∀ v : ι → ℝ, (univ.filter fun i => v i ≠ 0).card ≤ k → 0 ≤ v ⬝ᵥ T *ᵥ v)
    (v : ι → ℂ) (hv : (univ.filter fun i => v i ≠ 0).card ≤ k) :
    0 ≤ (star v ⬝ᵥ (T.map (↑)) *ᵥ v).re := by
  rw [re_star_dotProduct_mulVec]
  refine add_nonneg (hT _ ((card_le_card fun i hi => ?_).trans hv))
    (hT _ ((card_le_card fun i hi => ?_).trans hv))
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun h => hi (by simp [h])
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun h => hi (by simp [h])

omit [DecidableEq ι] in
/-- Lemma 1.1(c) of the written proof: `v* T v` is real for symmetric real `T`. -/
theorem im_star_dotProduct_mulVec_eq_zero (T : Matrix ι ι ℝ) (hT : Tᵀ = T) (v : ι → ℂ) :
    (star v ⬝ᵥ (T.map (↑)) *ᵥ v).im = 0 := by
  have hs : ∀ i j, T j i = T i j := fun i j => by
    simpa using congrFun (congrFun hT i) j
  have h : (star v ⬝ᵥ (T.map (↑)) *ᵥ v).im =
      ∑ i, ∑ j, T i j * (v i).re * (v j).im - ∑ i, ∑ j, T i j * (v i).im * (v j).re := by
    simp only [dotProduct, mulVec, Complex.im_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [h, sum_comm (f := fun i j => T i j * (v i).im * (v j).re), sub_eq_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs]
  ring

/-- Lemma 1.4(b) of the written proof, first coherence matrix. -/
theorem coherence_B_mem_GFW_of_atoms {k r : ℕ} (x y : Fin r → ι → ℂ)
    (hw : ∀ s, (univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) {B : Matrix ι ι ℝ}
    (hB : ∀ i j, (B i j : ℂ) = ∑ s, x s i * y s i * star (x s j * y s j)) :
    B ∈ GFW ι k := by
  have : B = Matrix.of fun i j => (∑ s, (x s i * y s i) * star (x s j * y s j)).re := by
    ext i j
    rw [of_apply, ← hB, Complex.ofReal_re]
  rw [this]
  refine re_gram_mem_GFW (fun s i => x s i * y s i) fun s =>
    (card_le_card fun i hi => ?_).trans (hw s)
  simp only [mem_filter, mem_univ, true_and, ne_eq, mul_eq_zero, not_or] at hi ⊢
  exact Or.inl hi.1

/-- Lemma 1.4(b) of the written proof, second coherence matrix. -/
theorem coherence_C_mem_GFW_of_atoms {k r : ℕ} (x y : Fin r → ι → ℂ)
    (hw : ∀ s, (univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) {C : Matrix ι ι ℝ}
    (hC : ∀ i j, (C i j : ℂ) = ∑ s, x s i * star (y s i) * star (x s j * star (y s j))) :
    C ∈ GFW ι k := by
  have : C = Matrix.of fun i j =>
      (∑ s, (x s i * star (y s i)) * star (x s j * star (y s j))).re := by
    ext i j
    rw [of_apply, ← hC, Complex.ofReal_re]
  rw [this]
  refine re_gram_mem_GFW (fun s i => x s i * star (y s i)) fun s =>
    (card_le_card fun i hi => ?_).trans (hw s)
  simp only [mem_filter, mem_univ, true_and, ne_eq, mul_eq_zero, not_or] at hi ⊢
  exact Or.inl hi.1

omit [Fintype ι] [DecidableEq ι] in
/-- Lemma 1.4(b) of the written proof, population part. -/
theorem atom_population_le_of_atoms {r : ℕ} (x y : Fin r → ι → ℂ) {A : Matrix ι ι ℝ}
    (hA : ∀ i j, A i j = ∑ s, ‖x s i‖ ^ 2 * ‖y s j‖ ^ 2) (s : Fin r) (u v : ι) :
    ‖x s u‖ ^ 2 * ‖y s v‖ ^ 2 ≤ A u v := by
  rw [hA]
  exact single_le_sum (f := fun s => ‖x s u‖ ^ 2 * ‖y s v‖ ^ 2) (fun _ _ => by positivity)
    (mem_univ s)

/-- Lemma 1.4(b) of the written proof, coherence part. -/
theorem GInTCP.coherence_mem_GFW {k : ℕ} {A B C : Matrix ι ι ℝ} (h : GInTCP k A B C) :
    B ∈ GFW ι k ∧ C ∈ GFW ι k := by
  obtain ⟨r, x, y, hw, -, hB, hC⟩ := h
  exact ⟨coherence_B_mem_GFW_of_atoms x y hw hB, coherence_C_mem_GFW_of_atoms x y hw hC⟩

omit [DecidableEq ι] in
/-- Lemma 1.4(b) of the written proof, population part. -/
theorem GInTCP.exists_atoms_population_le {k : ℕ} {A B C : Matrix ι ι ℝ}
    (h : GInTCP k A B C) :
    ∃ (r : ℕ) (x y : Fin r → ι → ℂ),
      (∀ s, (univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) ∧
      (∀ i j, A i j = ∑ s, ‖x s i‖ ^ 2 * ‖y s j‖ ^ 2) ∧
      (∀ i j, (B i j : ℂ) = ∑ s, x s i * y s i * star (x s j * y s j)) ∧
      (∀ i j, (C i j : ℂ) = ∑ s, x s i * star (y s i) * star (x s j * star (y s j))) ∧
      ∀ s u v, ‖x s u‖ ^ 2 * ‖y s v‖ ^ 2 ≤ A u v := by
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := h
  exact ⟨r, x, y, hw, hA, hB, hC, atom_population_le_of_atoms x y hA⟩

end FactorWidthTwoPptChannelCompositions.ConeFacts
