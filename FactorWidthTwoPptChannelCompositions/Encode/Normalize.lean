/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encode.Basic
public import FactorWidthTwoPptChannelCompositions.Encoding.Defs
public import Mathlib.Algebra.Order.Star.Real

/-! # Normalization and noise

Lemma 3.4 of the written proof over a finite index type `ι` with an enumeration `e : ι ≃ Fin d`,
`d > 0`. Let `(Â, L̂, L̂)` and `(D̂, Ê, Ê)` be real PPT triples (`PPTPair`), `c_j` the column sums
of `Â`, `g` and `g'` positive vectors and `f_j = ∑ i, g_i⁻² D̂_ij`.

* Part (a): if `c_j g_j² ≤ 1` and `f_j g'_j² ≤ 1` for all `j`, the filtered triples `outerBase` and
  `innerBase` are real PPT triples with column-stochastic populations. For `0 < ε ≤ 1` the mixtures
  of such triples with the completely depolarizing channel are strictly PPT channels.
* Part (b): let `(P̂, V̂, V̂)` be the composite of the two given triples, `0 ≤ ν ≤ 1/2`,
  `0 ≤ ε ≤ 1`, and let `c_j g_j²` and `f_j g'_j²` lie in `[1 - ν, 1]` for all `j`. The composite of
  the two mixtures is `(1 - ε)² (P̂ G'², G' V̂ G', G' V̂ G') + (N, dg N, dg N)` with
  `0 ≤ N_ij ≤ g'_j² (ν + ε) M_ij`, `M_ij = 2 c_i D̂_ij + 4 f_j`.
* Part (c): let `k ≥ 1`, `0 ≤ ε ≤ 1`, and `c_j g_j² ≤ 1` and `f_j g'_j² ≤ 1` for all `j`. If `L̂`
  (or `Ê`) lies in `FW_k`, so does the coherence of the outer (or inner) mixture. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Encode

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `PPTPair A B`: the triple `(A, B, B)` is a real PPT triple in the form of Lemma 1.2(b) of the
written proof: `B` is symmetric, positive semidefinite and has the diagonal of `A`, `A ≥ 0`
entrywise, and `B_ij² ≤ A_ij A_ji` for `i ≠ j`. -/
def PPTPair (A B : Matrix ι ι ℝ) : Prop :=
  (∀ i j, B j i = B i j) ∧ (∀ i, B i i = A i i) ∧ (∀ i j, 0 ≤ A i j) ∧ B.PosSemidef ∧
    ∀ i j, i ≠ j → B i j ^ 2 ≤ A i j * A j i

/-- Entries of the outer base population (Section 3.4). -/
theorem outerBase_fst_apply (Ah Lh : Matrix ι ι ℝ) (g : ι → ℝ) (i j : ι) :
    (outerBase Ah Lh g).1 i j =
      Ah i j * g j ^ 2 + if i = j then 1 - colSum Ah j * g j ^ 2 else 0 := by
  by_cases h : i = j <;> simp [outerBase, mul_diagonal, diagonal_apply, h]

/-- Entries of the outer base coherence (Section 3.4). -/
theorem outerBase_snd_apply (Ah Lh : Matrix ι ι ℝ) (g : ι → ℝ) (i j : ι) :
    (outerBase Ah Lh g).2 i j =
      g i * Lh i j * g j + if i = j then 1 - colSum Ah j * g j ^ 2 else 0 := by
  by_cases h : i = j <;> simp [outerBase, mul_diagonal, diagonal_mul, diagonal_apply, h]

/-- Entries of the inner base population (Section 3.4). -/
theorem innerBase_fst_apply (Dh Eh : Matrix ι ι ℝ) (g g' : ι → ℝ) (i j : ι) :
    (innerBase Dh Eh g g').1 i j =
      (g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2 + if i = j then 1 - fVec Dh g j * g' j ^ 2 else 0 := by
  by_cases h : i = j <;> simp [innerBase, mul_diagonal, diagonal_mul, diagonal_apply, h]

/-- Entries of the inner base coherence (Section 3.4). -/
theorem innerBase_snd_apply (Dh Eh : Matrix ι ι ℝ) (g g' : ι → ℝ) (i j : ι) :
    (innerBase Dh Eh g g').2 i j =
      (g i)⁻¹ * g' i * Eh i j * ((g j)⁻¹ * g' j) +
        if i = j then 1 - fVec Dh g j * g' j ^ 2 else 0 := by
  by_cases h : i = j <;> simp [innerBase, mul_diagonal, diagonal_mul, diagonal_apply, h]

/-- The PSD part of Lemma 3.4(a): a congruence by a diagonal matrix plus a nonnegative diagonal
matrix is positive semidefinite. -/
theorem posSemidef_congr_add_diag (L : Matrix ι ι ℝ) (hL : L.PosSemidef) (u l : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) : (diagonal u * L * diagonal u + diagonal l).PosSemidef := by
  refine PosSemidef.add ?_ (PosSemidef.diagonal fun i => hl i)
  have := hL.conjTranspose_mul_mul_same (diagonal u)
  rwa [diagonal_conjTranspose, star_trivial] at this

/-- Lemma 3.4(a) of the written proof, outer triple before mixing. -/
theorem outerBase_ppt (Ah Lh : Matrix ι ι ℝ) (g : ι → ℝ) (h : PPTPair Ah Lh)
    (hg : ∀ j, 0 < g j) (hc : ∀ j, colSum Ah j * g j ^ 2 ≤ 1) :
    PPTPair (outerBase Ah Lh g).1 (outerBase Ah Lh g).2 ∧
      ∀ j, ∑ i, (outerBase Ah Lh g).1 i j = 1 := by
  obtain ⟨hs, hd, hA, hB, hp⟩ := h
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun i j => ?_, ?_, fun i j hij => ?_⟩, fun j => ?_⟩
  · simp only [outerBase_snd_apply, hs i j]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]; ring
  · simp only [outerBase_snd_apply, outerBase_fst_apply, hd i]; ring
  · rw [outerBase_fst_apply]
    have := hA i j
    have := hc j
    split_ifs <;> nlinarith [sq_nonneg (g j)]
  · exact posSemidef_congr_add_diag Lh hB g _ fun i => by linarith [hc i]
  · simp only [outerBase_snd_apply, outerBase_fst_apply, if_neg hij, if_neg (Ne.symm hij),
      add_zero]
    have := hp i j hij
    have h2 : 0 ≤ g i ^ 2 * g j ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this h2]
  · simp only [outerBase_fst_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.sum_mul, colSum]
    ring

/-- Lemma 3.4(a) of the written proof, inner triple before mixing. -/
theorem innerBase_ppt (Dh Eh : Matrix ι ι ℝ) (g g' : ι → ℝ) (h : PPTPair Dh Eh)
    (hg : ∀ j, 0 < g j) (hg' : ∀ j, 0 < g' j) (hf : ∀ j, fVec Dh g j * g' j ^ 2 ≤ 1) :
    PPTPair (innerBase Dh Eh g g').1 (innerBase Dh Eh g g').2 ∧
      ∀ j, ∑ i, (innerBase Dh Eh g g').1 i j = 1 := by
  obtain ⟨hs, hd, hA, hB, hp⟩ := h
  refine ⟨⟨fun i j => ?_, fun i => ?_, fun i j => ?_, ?_, fun i j hij => ?_⟩, fun j => ?_⟩
  · simp only [innerBase_snd_apply, hs i j]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]; ring
  · simp only [innerBase_snd_apply, innerBase_fst_apply, hd i]; ring
  · rw [innerBase_fst_apply]
    have := hA i j
    have := hf j
    have : 0 ≤ (g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2 := by positivity
    split_ifs <;> linarith
  · have := posSemidef_congr_add_diag Eh hB (fun i => (g i)⁻¹ * g' i)
      (fun j => 1 - fVec Dh g j * g' j ^ 2) fun i => by linarith [hf i]
    convert this using 1
    ext i j
    simp [innerBase, diagonal_apply]
  · simp only [innerBase_snd_apply, innerBase_fst_apply, if_neg hij, if_neg (Ne.symm hij),
      add_zero]
    have := hp i j hij
    have h2 : 0 ≤ ((g i)⁻¹ * g' i * ((g j)⁻¹ * g' j)) ^ 2 := by positivity
    have h3 := mul_le_mul_of_nonneg_left this h2
    nlinarith [h3]
  · simp only [innerBase_fst_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ← Finset.sum_mul, fVec]
    ring

/-- The columns of `ÂG² + Λ` sum to `1` (proof of Lemma 3.4(a)). -/
theorem outerBase_colSum (Ah Lh : Matrix ι ι ℝ) (g : ι → ℝ) (j : ι) :
    ∑ i, (outerBase Ah Lh g).1 i j = 1 := by
  simp only [outerBase_fst_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul, colSum]
  ring

/-- The columns of `G⁻² D̂ G'² + Λ'` sum to `1` (proof of Lemma 3.4(a)). -/
theorem innerBase_colSum (Dh Eh : Matrix ι ι ℝ) (g g' : ι → ℝ) (j : ι) :
    ∑ i, (innerBase Dh Eh g g').1 i j = 1 := by
  simp only [innerBase_fst_apply, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ← Finset.sum_mul, fVec]
  ring

/-- The population `(1 - ε) A + ε J / d` of the mixture with the completely depolarizing
channel, over `ι`. -/
noncomputable def mixPop (d : ℕ) (ε : ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - ε) • A + (ε / d) • Matrix.of fun _ _ => 1

/-- The coherence `(1 - ε) B + ε I / d` of the mixture with the completely depolarizing
channel, over `ι`. -/
noncomputable def mixCoh (d : ℕ) (ε : ℝ) (B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 - ε) • B + (ε / d) • 1

/-- The coherence matrix of the composite of two triples `(A₁, B₁, B₁)` and `(A₂, B₂, B₂)` with
symmetric `B₂` and composite population `M`: the diagonal of `M`, and `2 (B₁)_ij (B₂)_ij` off
the diagonal (Lemma 1.3). -/
noncomputable def compCoh (M B₁ B₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i = j then M i i else 2 * B₁ i j * B₂ i j

/-- Mixing commutes with reindexing (needed to compute the triples of Lemma 3.4 over `ι`). -/
theorem mixDelta_reindex {d : ℕ} (e : ι ≃ Fin d) (ε : ℝ) (A B : Matrix ι ι ℝ) :
    mixDelta d ε ⟨A.submatrix e.symm e.symm, B.submatrix e.symm e.symm,
      B.submatrix e.symm e.symm⟩ =
      ⟨(mixPop d ε A).submatrix e.symm e.symm, (mixCoh d ε B).submatrix e.symm e.symm,
        (mixCoh d ε B).submatrix e.symm e.symm⟩ := by
  simp only [mixDelta, mixPop, mixCoh, DOCTriple.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> simp [one_apply]

/-- Lemma 1.3 of the written proof for two reindexed triples with equal coherences. -/
theorem comp_reindex {d : ℕ} (e : ι ≃ Fin d) (A₁ B₁ A₂ B₂ : Matrix ι ι ℝ)
    (hB₂ : ∀ i j, B₂ j i = B₂ i j) :
    (⟨A₁.submatrix e.symm e.symm, B₁.submatrix e.symm e.symm, B₁.submatrix e.symm e.symm⟩ :
      DOCTriple d).comp
      ⟨A₂.submatrix e.symm e.symm, B₂.submatrix e.symm e.symm, B₂.submatrix e.symm e.symm⟩ =
      ⟨(A₁ * A₂).submatrix e.symm e.symm, (compCoh (A₁ * A₂) B₁ B₂).submatrix e.symm e.symm,
        (compCoh (A₁ * A₂) B₁ B₂).submatrix e.symm e.symm⟩ := by
  simp only [DOCTriple.comp, DOCTriple.mk.injEq, submatrix_mul_equiv]
  refine ⟨trivial, ?_, ?_⟩ <;> ext i j <;>
    simp only [of_apply, submatrix_apply, compCoh, EmbeddingLike.apply_eq_iff_eq, hB₂] <;>
    split_ifs <;> first | rfl | ring

/-- Symmetry of the mixed coherence, needed for the product formula of Lemma 3.4(b). -/
theorem mixCoh_symm {d : ℕ} {ε : ℝ} {B : Matrix ι ι ℝ} (hB : ∀ i j, B j i = B i j) (i j : ι) :
    mixCoh d ε B j i = mixCoh d ε B i j := by
  simp only [mixCoh, Matrix.add_apply, Matrix.smul_apply, hB i j, one_apply, eq_comm]

/-- Lemma 3.4(a) of the written proof after reindexing to `Fin d`. -/
theorem mix_props {d : ℕ} (hd : 0 < d) (e : ι ≃ Fin d) (A B : Matrix ι ι ℝ) (h : PPTPair A B)
    (hcol : ∀ j, ∑ i, A i j = 1) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (mixDelta d ε ⟨A.submatrix e.symm e.symm, B.submatrix e.symm e.symm,
      B.submatrix e.symm e.symm⟩).IsRealDOC ∧
    IsChannel (docMap (mixDelta d ε ⟨A.submatrix e.symm e.symm, B.submatrix e.symm e.symm,
      B.submatrix e.symm e.symm⟩)) ∧
    IsStrictPPT (docMap (mixDelta d ε ⟨A.submatrix e.symm e.symm, B.submatrix e.symm e.symm,
      B.submatrix e.symm e.symm⟩)) := by
  obtain ⟨hs, hdg, hA, hB, hp⟩ := h
  have hBs : (B.submatrix e.symm e.symm).PosSemidef := hB.submatrix _
  have hsy : (B.submatrix e.symm e.symm).IsSymm := IsSymm.ext fun i j => hs _ _
  refine mixDelta_props hd _ ⟨hsy, hsy, fun i => ⟨hdg _, hdg _⟩⟩ (fun i j => hA _ _) hBs hBs
    (fun i j hij => hp _ _ (e.symm.injective.ne hij))
    (fun i j hij => hp _ _ (e.symm.injective.ne hij)) (fun j => ?_) hε hε1
  exact (Equiv.sum_comp e.symm (fun x => A x (e.symm j))).trans (hcol _)

/-- Lemma 3.4(c) of the written proof: the coherence of the mixed outer triple stays in
`FW_k`. -/
theorem mixCoh_outer_mem {k : ℕ} (hk : 1 ≤ k) {d : ℕ} {ε : ℝ} (hε1 : ε ≤ 1) (hε : 0 ≤ ε)
    (Ah Lh : Matrix ι ι ℝ) (g : ι → ℝ) (hg : ∀ j, 0 < g j)
    (hc : ∀ j, colSum Ah j * g j ^ 2 ≤ 1) (hL : Lh ∈ GFW ι k) :
    mixCoh d ε (outerBase Ah Lh g).2 ∈ GFW ι k := by
  refine GFW_add_mem (GFW_smul_mem (GFW_add_mem ((GFW_diag_congr_iff Lh g hg).mpr hL)
    (GFW_mono hk (GFW_diagonal _ fun j => by linarith [hc j]))) (by linarith))
    (GFW_smul_mem ?_ (by positivity))
  rw [← diagonal_one]
  exact GFW_mono hk (GFW_diagonal _ fun _ => zero_le_one)

/-- Lemma 3.4(c) of the written proof: the coherence of the mixed inner triple stays in
`FW_k`. -/
theorem mixCoh_inner_mem {k : ℕ} (hk : 1 ≤ k) {d : ℕ} {ε : ℝ} (hε1 : ε ≤ 1) (hε : 0 ≤ ε)
    (Dh Eh : Matrix ι ι ℝ) (g g' : ι → ℝ) (hg : ∀ j, 0 < g j) (hg' : ∀ j, 0 < g' j)
    (hf : ∀ j, fVec Dh g j * g' j ^ 2 ≤ 1) (hE : Eh ∈ GFW ι k) :
    mixCoh d ε (innerBase Dh Eh g g').2 ∈ GFW ι k := by
  have hpos : ∀ i, 0 < (g i)⁻¹ * g' i := fun i => mul_pos (inv_pos.mpr (hg i)) (hg' i)
  refine GFW_add_mem (GFW_smul_mem (GFW_add_mem
    ((GFW_diag_congr_iff Eh (fun i => (g i)⁻¹ * g' i) hpos).mpr hE)
    (GFW_mono hk (GFW_diagonal _ fun j => by linarith [hf j]))) (by linarith))
    (GFW_smul_mem ?_ (by positivity))
  rw [← diagonal_one]
  exact GFW_mono hk (GFW_diagonal _ fun _ => zero_le_one)

/-- Entries of a mixed column-stochastic population (proof of Lemma 3.4(b)). -/
theorem mixPop_props {d : ℕ} (hd : Fintype.card ι = d) (hdpos : 0 < d) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (A : Matrix ι ι ℝ) (hA : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, ∑ i, A i j = 1) :
    (∀ i j, 0 ≤ mixPop d ε A i j) ∧ (∀ j, ∑ i, mixPop d ε A i j = 1) ∧
      ∀ i j, mixPop d ε A i j ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
  have h0 : ∀ i j, 0 ≤ mixPop d ε A i j := fun i j => by
    simp only [mixPop, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one]
    have := hA i j
    have : 0 ≤ 1 - ε := by linarith
    positivity
  have h1 : ∀ j, ∑ i, mixPop d ε A i j = 1 := fun j => by
    simp only [mixPop, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_one,
      Finset.sum_add_distrib, ← Finset.mul_sum, hcol j, Finset.sum_const, Finset.card_univ, hd,
      nsmul_eq_mul]
    field_simp
    ring
  refine ⟨h0, h1, fun i j => ?_⟩
  rw [← h1 j]
  exact Finset.single_le_sum (f := fun i => mixPop d ε A i j) (fun i _ => h0 i j)
    (Finset.mem_univ i)

/-- Lemma 3.4(b) of the written proof: the composite population is column stochastic, and it is
`(1 - ε)² P̂ G'² + N` with `0 ≤ N_ij ≤ g'_j² (ν + ε) (2 c_i D̂_ij + 4 f_j)`. -/
theorem noise_bounds (Ah Lh Dh Eh : Matrix ι ι ℝ) (g g' : ι → ℝ) {d : ℕ}
    (hd : Fintype.card ι = d) (hdpos : 0 < d) {ν ε : ℝ} (hν : 0 ≤ ν) (hν2 : ν ≤ 1 / 2)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hAh : ∀ i j, 0 ≤ Ah i j) (hDh : ∀ i j, 0 ≤ Dh i j)
    (hg : ∀ j, 0 < g j) (hg' : ∀ j, 0 < g' j)
    (hc : ∀ j, 1 - ν ≤ colSum Ah j * g j ^ 2 ∧ colSum Ah j * g j ^ 2 ≤ 1)
    (hf : ∀ j, 1 - ν ≤ fVec Dh g j * g' j ^ 2 ∧ fVec Dh g j * g' j ^ 2 ≤ 1) :
    (∀ j, ∑ i, (mixPop d ε (outerBase Ah Lh g).1 * mixPop d ε (innerBase Dh Eh g g').1) i j
      = 1) ∧
    (∀ i j, 0 ≤ (mixPop d ε (outerBase Ah Lh g).1 * mixPop d ε (innerBase Dh Eh g g').1 -
      (1 - ε) ^ 2 • (Ah * Dh * diagonal fun j => g' j ^ 2)) i j) ∧
    ∀ i j, (mixPop d ε (outerBase Ah Lh g).1 * mixPop d ε (innerBase Dh Eh g g').1 -
      (1 - ε) ^ 2 • (Ah * Dh * diagonal fun j => g' j ^ 2)) i j ≤
      g' j ^ 2 * (ν + ε) * (2 * colSum Ah i * Dh i j + 4 * fVec Dh g j) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
  set A2 := (outerBase Ah Lh g).1 with hA2
  set D2 := (innerBase Dh Eh g g').1 with hD2
  have hA2n : ∀ i j, 0 ≤ A2 i j := fun i j => by
    rw [hA2, outerBase_fst_apply]
    have := hAh i j; have := (hc j).2
    split_ifs <;> nlinarith [sq_nonneg (g j)]
  have hD2n : ∀ i j, 0 ≤ D2 i j := fun i j => by
    rw [hD2, innerBase_fst_apply]
    have := hDh i j; have := (hf j).2
    have : 0 ≤ (g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2 := by positivity
    split_ifs <;> linarith
  obtain ⟨hM1n, hM1c, hM1le⟩ := mixPop_props hd hdpos hε hε1 A2 hA2n (outerBase_colSum Ah Lh g)
  obtain ⟨hM2n, hM2c, -⟩ := mixPop_props hd hdpos hε hε1 D2 hD2n (innerBase_colSum Dh Eh g g')
  set M1 := mixPop d ε A2
  set M2 := mixPop d ε D2
  refine ⟨fun j => ?_, ?_⟩
  · simp only [mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hM1c, one_mul, hM2c]
  -- the decomposition `M1 = a + r`, `M2 = b + w`
  set lam : ι → ℝ := fun j => 1 - colSum Ah j * g j ^ 2 with hlam
  set lam' : ι → ℝ := fun j => 1 - fVec Dh g j * g' j ^ 2 with hlam'
  have hM1 : ∀ i k, M1 i k = (1 - ε) * (Ah i k * g k ^ 2) +
      ((1 - ε) * (if i = k then lam k else 0) + ε / d) := fun i k => by
    simp only [M1, mixPop, hA2, outerBase_fst_apply, Matrix.add_apply, Matrix.smul_apply,
      of_apply, smul_eq_mul, mul_one, lam]; ring
  have hM2 : ∀ k j, M2 k j = (1 - ε) * ((g k)⁻¹ ^ 2 * Dh k j * g' j ^ 2) +
      ((1 - ε) * (if k = j then lam' j else 0) + ε / d) := fun k j => by
    simp only [M2, mixPop, hD2, innerBase_fst_apply, Matrix.add_apply, Matrix.smul_apply,
      of_apply, smul_eq_mul, mul_one, lam']; ring
  have hN : ∀ i j, (M1 * M2 - (1 - ε) ^ 2 • (Ah * Dh * diagonal fun j => g' j ^ 2)) i j =
      ∑ k, (M1 i k * ((1 - ε) * (if k = j then lam' j else 0) + ε / d) +
        ((1 - ε) * (if i = k then lam k else 0) + ε / d) *
          ((1 - ε) * ((g k)⁻¹ ^ 2 * Dh k j * g' j ^ 2))) := fun i j => by
    rw [Matrix.sub_apply, Matrix.smul_apply, mul_diagonal, mul_apply, mul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hM1 i k, hM2 k j]
    have hgk : g k ^ 2 * (g k)⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (hg k).ne', one_pow]
    linear_combination (1 - ε) ^ 2 * Ah i k * Dh k j * g' j ^ 2 * hgk
  have hlam0 : ∀ j, 0 ≤ lam j ∧ lam j ≤ ν := fun j => ⟨by simp only [lam]; linarith [(hc j).2],
    by simp only [lam]; linarith [(hc j).1]⟩
  have hlam0' : ∀ j, 0 ≤ lam' j ∧ lam' j ≤ ν := fun j =>
    ⟨by simp only [lam']; linarith [(hf j).2], by simp only [lam']; linarith [(hf j).1]⟩
  have h1ε : 0 ≤ 1 - ε := by linarith
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [hN]
    refine Finset.sum_nonneg fun k _ => ?_
    have := hM1n i k; have := hDh k j; have := hlam0 k; have := hlam0' j
    have : 0 ≤ (if k = j then lam' j else 0) := by split_ifs <;> linarith
    have : 0 ≤ (if i = k then lam k else 0) := by split_ifs <;> linarith
    positivity
  · rw [hN, Finset.sum_add_distrib]
    have e1 : ∑ k, M1 i k * ((1 - ε) * (if k = j then lam' j else 0) + ε / d) =
        (1 - ε) * lam' j * M1 i j + ε / d * ∑ k, M1 i k := by
      have : ∀ k, M1 i k * ((1 - ε) * (if k = j then lam' j else 0) + ε / d) =
          (if k = j then (1 - ε) * lam' j * M1 i j else 0) + ε / d * M1 i k := fun k => by
        split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, Finset.sum_ite_eq',
        if_pos (Finset.mem_univ _), Finset.mul_sum]
    have e2 : ∑ k, ((1 - ε) * (if i = k then lam k else 0) + ε / d) *
        ((1 - ε) * ((g k)⁻¹ ^ 2 * Dh k j * g' j ^ 2)) =
        (1 - ε) ^ 2 * lam i * ((g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2) +
          ε / d * ((1 - ε) * (fVec Dh g j * g' j ^ 2)) := by
      have : ∀ k, ((1 - ε) * (if i = k then lam k else 0) + ε / d) *
          ((1 - ε) * ((g k)⁻¹ ^ 2 * Dh k j * g' j ^ 2)) =
          (if i = k then (1 - ε) ^ 2 * lam i * ((g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2) else 0) +
            ε / d * (1 - ε) * g' j ^ 2 * ((g k)⁻¹ ^ 2 * Dh k j) := fun k => by
        split_ifs with h
        · subst h; ring
        · ring
      rw [Finset.sum_congr rfl fun k _ => this k, Finset.sum_add_distrib, Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _), ← Finset.mul_sum, fVec]
      ring
    rw [e1, e2]
    have hrow : ∑ k, M1 i k ≤ d := by
      calc ∑ k, M1 i k ≤ ∑ _k : ι, (1 : ℝ) := Finset.sum_le_sum fun k _ => hM1le i k
        _ = d := by simp [hd]
    have t1 : (1 - ε) * lam' j * M1 i j ≤ ν := by
      have hM := hM1le i j; have hM0 := hM1n i j; obtain ⟨hl0, hl1⟩ := hlam0' j
      have h2 : 0 ≤ (1 - ε) * lam' j := mul_nonneg h1ε hl0
      have h3 : (1 - ε) * lam' j ≤ lam' j := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hM h2]
    have t2 : ε / d * ∑ k, M1 i k ≤ ε := by
      calc ε / d * ∑ k, M1 i k ≤ ε / d * d := mul_le_mul_of_nonneg_left hrow (by positivity)
        _ = ε := div_mul_cancel₀ ε hd'.ne'
    have hgi : (g i)⁻¹ ^ 2 ≤ 2 * colSum Ah i := by
      have := (hc i).1
      have hgi2 : 0 < g i ^ 2 := pow_pos (hg i) 2
      rw [inv_pow, inv_le_iff_one_le_mul₀ hgi2]
      nlinarith
    have t3 : (1 - ε) ^ 2 * lam i * ((g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2) ≤
        ν * (2 * colSum Ah i * Dh i j * g' j ^ 2) := by
      obtain ⟨hl0, hl1⟩ := hlam0 i
      have hD0 := hDh i j
      have h1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      have h2 : 0 ≤ (g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2 := by positivity
      have h3 : (g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2 ≤ 2 * colSum Ah i * Dh i j * g' j ^ 2 := by
        gcongr
      have h4 : (1 - ε) ^ 2 * lam i ≤ ν := by nlinarith [sq_nonneg (1 - ε)]
      have h5 : 0 ≤ (1 - ε) ^ 2 * lam i := by positivity
      calc (1 - ε) ^ 2 * lam i * ((g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2)
          ≤ ν * ((g i)⁻¹ ^ 2 * Dh i j * g' j ^ 2) := mul_le_mul_of_nonneg_right h4 h2
        _ ≤ ν * (2 * colSum Ah i * Dh i j * g' j ^ 2) := mul_le_mul_of_nonneg_left h3 hν
    have t4 : ε / d * ((1 - ε) * (fVec Dh g j * g' j ^ 2)) ≤ ε := by
      have := (hf j).2
      have h0 : 0 ≤ fVec Dh g j * g' j ^ 2 := by linarith [(hf j).1]
      have h1 : (1 - ε) * (fVec Dh g j * g' j ^ 2) ≤ 1 := by nlinarith
      have h2 : ε / d ≤ ε := div_le_self hε hd1
      have h3 : 0 ≤ (1 - ε) * (fVec Dh g j * g' j ^ 2) := mul_nonneg h1ε h0
      nlinarith [mul_le_mul_of_nonneg_left h1 (div_nonneg hε hd'.le)]
    have hf2 : 1 ≤ 2 * (fVec Dh g j * g' j ^ 2) := by linarith [(hf j).1]
    have hc0 : 0 ≤ colSum Ah i := by
      exact Finset.sum_nonneg fun k _ => hAh k i
    have hf0 : 0 ≤ fVec Dh g j * g' j ^ 2 := by linarith
    have hgj : 0 ≤ g' j ^ 2 := sq_nonneg _
    have hD0 := hDh i j
    nlinarith [mul_nonneg hν hf0, mul_nonneg hε hf0, mul_nonneg (mul_nonneg hε hc0)
      (mul_nonneg hD0 hgj)]

/-- Lemma 3.4(b) of the written proof, coherences: both composite coherences are
`(1 - ε)² G' V̂ G' + dg N`. -/
theorem compCoh_eq (Ah Lh Dh Eh Vh : Matrix ι ι ℝ) (g g' : ι → ℝ) {d : ℕ} {ε : ℝ}
    (hg : ∀ j, 0 < g j) (hVd : ∀ i, Vh i i = (Ah * Dh) i i)
    (hVo : ∀ i j, i ≠ j → Vh i j = 2 * Lh i j * Eh i j) :
    compCoh (mixPop d ε (outerBase Ah Lh g).1 * mixPop d ε (innerBase Dh Eh g g').1)
      (mixCoh d ε (outerBase Ah Lh g).2) (mixCoh d ε (innerBase Dh Eh g g').2) =
      (1 - ε) ^ 2 • (diagonal g' * Vh * diagonal g') +
        diagonal fun i => (mixPop d ε (outerBase Ah Lh g).1 *
          mixPop d ε (innerBase Dh Eh g g').1 -
          (1 - ε) ^ 2 • (Ah * Dh * diagonal fun j => g' j ^ 2)) i i := by
  ext i j
  simp only [compCoh, of_apply, Matrix.add_apply, Matrix.smul_apply, diagonal_apply,
    mul_diagonal, diagonal_mul, Matrix.sub_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, hVd]
    ring
  · simp only [hij, ite_false, add_zero, hVo i j hij, mixCoh, Matrix.add_apply,
      Matrix.smul_apply, outerBase_snd_apply, innerBase_snd_apply, one_apply, smul_eq_mul]
    have h1 : g i * (g i)⁻¹ = 1 := mul_inv_cancel₀ (hg i).ne'
    have h2 : g j * (g j)⁻¹ = 1 := mul_inv_cancel₀ (hg j).ne'
    linear_combination (2 * (1 - ε) ^ 2 * Lh i j * Eh i j * g' i * g' j) *
      ((g j)⁻¹ * g j * h1 + h2)

end FactorWidthTwoPptChannelCompositions.Encode
