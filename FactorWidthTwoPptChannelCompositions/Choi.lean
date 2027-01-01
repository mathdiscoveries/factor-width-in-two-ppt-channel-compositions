/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Cones
public import FactorWidthTwoPptChannelCompositions.ChoiFacts.Separable
public import Mathlib.Tactic.FieldSimp

/-! # Choi matrices of DOC maps

Section 1.2 and Lemma 1.4(a) of the written proof: the composition rule (Lemma 1.3, in the form
`docMap (T.comp S) = docMap T ∘ docMap S` for all triples), the positivity criterion for the Choi
matrix of a real DOC triple (Lemma 1.2), the partial transpose, trace preservation, mixing with
the completely depolarizing channel, and entanglement breaking of maps whose triple is TCP. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix
open scoped ComplexOrder

/-- Lemma 1.3 of the written proof, for all triples. -/
theorem docMap_comp_eq {d : ℕ} (T S : DOCTriple d) : docMap (T.comp S) = docMap T ∘ docMap S := by
  funext Y
  ext i j
  simp only [Function.comp_apply, docMap, DOCTriple.comp, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    ring
  · simp only [hij, Ne.symm hij, ite_false]
    push_cast
    ring

/-- Lemma 1.2(a) of the written proof (with `c = 0`), one direction. -/
theorem choi_posSemidef_of {d : ℕ} (T : DOCTriple d) (hT : T.IsRealDOC)
    (hA : ∀ i j, 0 ≤ T.A i j) (hB : T.B.PosSemidef)
    (hC : ∀ i j, i ≠ j → T.C i j ^ 2 ≤ T.A i j * T.A j i) : (choi (docMap T)).PosSemidef := by
  rw [ChoiFacts.choi_docMap_eq]
  exact ChoiFacts.posSemidef_map_ofReal (ChoiFacts.choiR_posSemidef T hT hA hB hC)

/-- Lemma 1.2(a) of the written proof, the partial transpose. -/
theorem partialTranspose_choi {d : ℕ} (T : DOCTriple d) (hT : T.IsRealDOC) :
    partialTranspose (choi (docMap T)) = choi (docMap ⟨T.A, T.C, T.B⟩) := by
  obtain ⟨hBs, hCs, -⟩ := hT
  have hBs' : ∀ i j, T.B j i = T.B i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hBs i) j
  have hCs' : ∀ i j, T.C j i = T.C i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hCs i) j
  rw [ChoiFacts.choi_docMap_eq, ChoiFacts.choi_docMap_eq]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [partialTranspose, Matrix.of_apply, Matrix.map_apply, ChoiFacts.choiR]
  congr 1
  by_cases hkl : k = l
  · subst hkl
    simp
  · simp only [Ne.symm hkl, hkl, ite_false]
    rw [add_comm]
    congr 1
    · by_cases h : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := h
        simp [hCs']
      · simp only [h, ite_false]
    · by_cases h : i = l ∧ j = k
      · obtain ⟨rfl, rfl⟩ := h
        simp [hBs']
      · simp only [h, ite_false]

/-- Lemma 1.2(c) of the written proof, one direction. -/
theorem trace_docMap_of_colSum {d : ℕ} (T : DOCTriple d) (h : ∀ j, ∑ i, T.A i j = 1)
    (Y : Matrix (Fin d) (Fin d) ℂ) : (docMap T Y).trace = Y.trace := by
  simp only [Matrix.trace, Matrix.diag, docMap, Matrix.of_apply, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, h k, Complex.ofReal_one, one_mul]

/-- The mixture `(1 - ε) Φ_T + ε Δ` of the DOC map of `T` with the completely depolarizing
channel `Δ`, whose triple is `(J/d, I/d, I/d)`. -/
noncomputable def mixDelta (d : ℕ) (ε : ℝ) (T : DOCTriple d) : DOCTriple d :=
  ⟨(1 - ε) • T.A + (ε / d) • Matrix.of (fun _ _ => 1), (1 - ε) • T.B + (ε / d) • 1,
    (1 - ε) • T.C + (ε / d) • 1⟩

namespace ChoiFacts

/-- Exchanging the two coherence matrices keeps the real symmetric convention (used for the
partial transpose in Lemma 3.4(a) of the written proof). -/
theorem isRealDOC_swap {d : ℕ} {T : DOCTriple d} (hT : T.IsRealDOC) :
    (⟨T.A, T.C, T.B⟩ : DOCTriple d).IsRealDOC :=
  ⟨hT.2.1, hT.1, fun i => ⟨(hT.2.2 i).2, (hT.2.2 i).1⟩⟩

/-- The mixture keeps the real symmetric convention (Lemma 3.4(a) of the written proof). -/
theorem mixDelta_isRealDOC {d : ℕ} (ε : ℝ) {T : DOCTriple d} (hT : T.IsRealDOC) :
    (mixDelta d ε T).IsRealDOC := by
  obtain ⟨hBs, hCs, hdiag⟩ := hT
  refine ⟨(hBs.smul _).add (isSymm_one.smul _), (hCs.smul _).add (isSymm_one.smul _),
    fun i => ?_⟩
  simp [mixDelta, (hdiag i).1, (hdiag i).2]

/-- The real Choi matrix of the mixture is that of `(1 - ε) T` plus `ε / d` times the identity
(the Choi matrix of the completely depolarizing channel, remark after Lemma 1.2 of the written
proof). -/
theorem choiR_mixDelta {d : ℕ} (ε : ℝ) (T : DOCTriple d) :
    choiR (mixDelta d ε T) =
      choiR ⟨(1 - ε) • T.A, (1 - ε) • T.B, (1 - ε) • T.C⟩ +
        Matrix.diagonal (fun _ => ε / d) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [choiR, mixDelta, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hkl : k = l
  · subst hkl
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · simp only [hkl, ite_false, and_false, add_zero]
    by_cases h1 : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h1
      simp [hkl]
    · by_cases h2 : i = l ∧ j = k
      · obtain ⟨rfl, rfl⟩ := h2
        simp [Ne.symm hkl]
      · simp [h1, h2]

/-- Lemma 3.4(a) of the written proof: the Choi matrix of the mixture is positive definite. -/
theorem posDef_choi_mixDelta {d : ℕ} (hd : 0 < d) (T : DOCTriple d) (hT : T.IsRealDOC)
    (hA : ∀ i j, 0 ≤ T.A i j) (hB : T.B.PosSemidef)
    (hC : ∀ i j, i ≠ j → T.C i j ^ 2 ≤ T.A i j * T.A j i)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : (choi (docMap (mixDelta d ε T))).PosDef := by
  obtain ⟨hBs, hCs, hdiag⟩ := hT
  have h1 : 0 ≤ 1 - ε := by linarith
  have hT' : (⟨(1 - ε) • T.A, (1 - ε) • T.B, (1 - ε) • T.C⟩ : DOCTriple d).IsRealDOC :=
    ⟨hBs.smul _, hCs.smul _, fun i => by simp [(hdiag i).1, (hdiag i).2]⟩
  have hpsd := choiR_posSemidef _ hT' (fun i j => by
      simpa using mul_nonneg h1 (hA i j)) (hB.smul h1)
    (fun i j hij => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      have := mul_le_mul_of_nonneg_left (hC i j hij) (sq_nonneg (1 - ε))
      nlinarith)
  rw [choi_docMap_eq, choiR_mixDelta, Matrix.map_add _ Complex.ofReal_add,
    Matrix.diagonal_map (by simp)]
  refine PosDef.posSemidef_add (posSemidef_map_ofReal hpsd) (posDef_diagonal_iff.mpr ?_)
  intro _
  exact Complex.zero_lt_real.mpr (div_pos hε (by exact_mod_cast hd))

end ChoiFacts

/-- Lemma 3.4(a) of the written proof: mixing a PPT trace-preserving real DOC map with the
completely depolarizing channel gives a strictly PPT channel. -/
theorem mixDelta_props {d : ℕ} (hd : 0 < d) (T : DOCTriple d) (hT : T.IsRealDOC)
    (hA : ∀ i j, 0 ≤ T.A i j) (hB : T.B.PosSemidef) (hC : T.C.PosSemidef)
    (hBA : ∀ i j, i ≠ j → T.B i j ^ 2 ≤ T.A i j * T.A j i)
    (hCA : ∀ i j, i ≠ j → T.C i j ^ 2 ≤ T.A i j * T.A j i) (hcol : ∀ j, ∑ i, T.A i j = 1)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (mixDelta d ε T).IsRealDOC ∧ IsChannel (docMap (mixDelta d ε T)) ∧
      IsStrictPPT (docMap (mixDelta d ε T)) := by
  refine ⟨ChoiFacts.mixDelta_isRealDOC ε hT,
    ⟨(ChoiFacts.posDef_choi_mixDelta hd T hT hA hB hCA hε hε1).posSemidef, ?_⟩,
    ChoiFacts.posDef_choi_mixDelta hd T hT hA hB hCA hε hε1, ?_⟩
  · refine trace_docMap_of_colSum _ (fun j => ?_)
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [mixDelta, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, hcol, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · rw [partialTranspose_choi _ (ChoiFacts.mixDelta_isRealDOC ε hT)]
    exact ChoiFacts.posDef_choi_mixDelta hd ⟨T.A, T.C, T.B⟩ (ChoiFacts.isRealDOC_swap hT) hA hC
      hBA hε hε1

/-- Lemma 1.4(a) of the written proof. -/
theorem isEntanglementBreaking_of_inTCP {d k : ℕ} (T : DOCTriple d) (h : InTCP k T) :
    IsEntanglementBreaking (docMap T) := by
  obtain ⟨r, x, y, -, hA, hB, hC⟩ := h
  exact ChoiFacts.isEntanglementBreaking_of_atoms T x y hA hB hC

end FactorWidthTwoPptChannelCompositions
