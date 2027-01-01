/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.ConeFacts.Caratheodory
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Few atoms suffice in a sum of atoms

For `x, y ∈ ℂ^ι` the atom `a(x, y)` has population entries `|x_i|² |y_j|²` and coherence entries
`z_i conj(z_j)` and `w_i conj(w_j)` with `z = x ⊙ y` and `w = x ⊙ conj(y)`. This file shows that
a finite sum of atoms of width at most `k` is also a sum of at most `5 |ι|² + 1` atoms of width at
most `k` (`tcp_exists_few`), by Carathéodory's theorem in the real vector space of triples (a real
matrix and two complex matrices, of real dimension `5 |ι|²`). This replaces the bound `3 |ι|²` of
Lemma 1.4(c) of the written proof. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.ConeFacts

open Finset

variable {ι : Type*} [Fintype ι]

/-- The atom `a(x, y)` as an element of the real vector space
`(ι × ι → ℝ) × (ι × ι → ℂ) × (ι × ι → ℂ)`: its population entries `|x_i|² |y_j|²` and its two
coherence matrices `z z*` and `w w*` with `z = x ⊙ y` and `w = x ⊙ conj(y)`. -/
noncomputable def atomVec (p : (ι → ℂ) × (ι → ℂ)) :
    (ι × ι → ℝ) × (ι × ι → ℂ) × (ι × ι → ℂ) :=
  (fun q => ‖p.1 q.1‖ ^ 2 * ‖p.2 q.2‖ ^ 2,
    fun q => p.1 q.1 * p.2 q.1 * star (p.1 q.2 * p.2 q.2),
    fun q => p.1 q.1 * star (p.2 q.1) * star (p.1 q.2 * star (p.2 q.2)))

/-- The linear functional on triples that sums all entries of the first component (the
population entries). -/
noncomputable def popSum : ((ι × ι → ℝ) × (ι × ι → ℂ) × (ι × ι → ℂ)) →ₗ[ℝ] ℝ where
  toFun e := ∑ q, e.1 q
  map_add' e e' := by simp [sum_add_distrib]
  map_smul' c e := by simp [mul_sum]

omit [Fintype ι] in
/-- Lemma 1.4(e) of the written proof. -/
theorem atomVec_smul {c : ℝ} (hc : 0 ≤ c) (x y : ι → ℂ) :
    atomVec (fun i => (Real.sqrt c : ℂ) * x i, y) = c • atomVec (x, y) := by
  have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have hst : star (Real.sqrt c : ℂ) = Real.sqrt c := Complex.conj_ofReal _
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext q <;>
    simp only [atomVec, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Complex.real_smul, star_mul', hst]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c),
      mul_pow, Real.sq_sqrt hc]
    ring
  · linear_combination (x q.1 * y q.1 * star (x q.2) * star (y q.2)) * hsq
  · linear_combination (x q.1 * star (y q.1) * star (x q.2) * star (star (y q.2))) * hsq

/-- Needed for the normalization of atoms in Lemma 1.4(c) of the written proof. -/
theorem atomVec_eq_zero_or_pos (p : (ι → ℂ) × (ι → ℂ)) :
    atomVec p = 0 ∨ 0 < popSum (atomVec p) := by
  have hnn : ∀ q : ι × ι, 0 ≤ ‖p.1 q.1‖ ^ 2 * ‖p.2 q.2‖ ^ 2 := fun q => by positivity
  have hsum : popSum (atomVec p) = ∑ q : ι × ι, ‖p.1 q.1‖ ^ 2 * ‖p.2 q.2‖ ^ 2 := rfl
  by_cases h0 : popSum (atomVec p) = 0
  · left
    rw [hsum] at h0
    have hq := (sum_eq_zero_iff_of_nonneg fun q _ => hnn q).1 h0
    have hz : ∀ i, p.1 i = 0 ∨ p.2 i = 0 := by
      intro i
      have := hq (i, i) (mem_univ _)
      simpa using this
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext q
    · simp only [atomVec, Prod.fst_zero, Pi.zero_apply]
      exact hq q (mem_univ _)
    · rcases hz q.1 with h | h <;> simp [atomVec, h]
    · rcases hz q.1 with h | h <;> simp [atomVec, h]
  · right
    exact lt_of_le_of_ne (by rw [hsum]; exact sum_nonneg fun q _ => hnn q) (Ne.symm h0)

/-- The dimension `5 |ι|²` of the space used here in place of the space of dimension `3 |ι|²` in the
proof of Lemma 1.4(c) of the written proof. -/
theorem finrank_triples :
    Module.finrank ℝ ((ι × ι → ℝ) × (ι × ι → ℂ) × (ι × ι → ℂ)) =
      5 * Fintype.card ι ^ 2 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_pi_fintype]
  simp only [Complex.finrank_real_complex, sum_const, card_univ, Fintype.card_prod, smul_eq_mul]
  ring

/-- Lemma 1.4(c) of the written proof (Carathéodory's theorem for sums of atoms), with the bound
`5 |ι|² + 1` in place of `3 |ι|²`. -/
theorem tcp_exists_few {k r : ℕ} (x y : Fin r → ι → ℂ)
    (hw : ∀ s, (univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) :
    ∃ (m : ℕ) (x' y' : Fin m → ι → ℂ), m ≤ 5 * Fintype.card ι ^ 2 + 1 ∧
      (∀ s, (univ.filter fun i => x' s i ≠ 0 ∨ y' s i ≠ 0).card ≤ k) ∧
      (∀ i j, ∑ s, ‖x' s i‖ ^ 2 * ‖y' s j‖ ^ 2 = ∑ s, ‖x s i‖ ^ 2 * ‖y s j‖ ^ 2) ∧
      (∀ i j, ∑ s, x' s i * y' s i * star (x' s j * y' s j) =
        ∑ s, x s i * y s i * star (x s j * y s j)) ∧
      (∀ i j, ∑ s, x' s i * star (y' s i) * star (x' s j * star (y' s j)) =
        ∑ s, x s i * star (y s i) * star (x s j * star (y s j))) := by
  classical
  have hscale : ∀ p : (ι → ℂ) × (ι → ℂ),
      (univ.filter fun i => p.1 i ≠ 0 ∨ p.2 i ≠ 0).card ≤ k → ∀ c : ℝ, 0 < c →
      ∃ b : (ι → ℂ) × (ι → ℂ), (univ.filter fun i => b.1 i ≠ 0 ∨ b.2 i ≠ 0).card ≤ k ∧
        atomVec b = c • atomVec p := by
    intro p hp c hc
    have hs : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne'
    refine ⟨(fun i => (Real.sqrt c : ℂ) * p.1 i, p.2), ?_, atomVec_smul hc.le p.1 p.2⟩
    simpa [hs] using hp
  obtain ⟨m, b, hm, hb, hsum⟩ := exists_few_of_sum atomVec
    (fun p : (ι → ℂ) × (ι → ℂ) => (univ.filter fun i => p.1 i ≠ 0 ∨ p.2 i ≠ 0).card ≤ k)
    popSum (fun p _ => atomVec_eq_zero_or_pos p) hscale (fun s => (x s, y s)) hw
  rw [finrank_triples] at hm
  refine ⟨m, fun s => (b s).1, fun s => (b s).2, hm, hb, fun i j => ?_, fun i j => ?_,
    fun i j => ?_⟩
  · have := congrArg (fun e => e.1 (i, j)) hsum
    simpa [Prod.fst_sum, Finset.sum_apply, atomVec] using this
  · have := congrArg (fun e => e.2.1 (i, j)) hsum
    simpa [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, atomVec] using this
  · have := congrArg (fun e => e.2.2 (i, j)) hsum
    simpa [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, atomVec] using this

end FactorWidthTwoPptChannelCompositions.ConeFacts
