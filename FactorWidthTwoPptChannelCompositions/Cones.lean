/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.PSDCone
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basis
public import FactorWidthTwoPptChannelCompositions.ConeFacts.TCPFew
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Algebra.Order.Star.Real

/-! # Factor-width cones and TCP cones over any finite index type

`GFW ι k` and `GInTCP k A B C` are `FW` and `InTCP` of `Defs` with the index type `Fin n`
replaced by any finite type `ι`; for `Fin n` they are the same by definition. The lemmas are
those of Sections 1.1 and 1.3 of the written proof: factor width as a least element, closure under
sums and nonnegative multiples, diagonal congruence (Lemma 1.5), real parts of complex Gram sums
(Lemma 1.1(a)), closedness (Lemma 1.1(b)), Carathéodory's bound on the number of atoms
(Lemma 1.4(c), here with `5 d² + 1` atoms in place of `3 d²`) and invariance under a change of index
type. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix
open scoped ENNReal

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `FW_k` over the index type `ι`: finite sums `∑ s, v_s v_sᵀ` of real vectors with at most
`k` nonzero coordinates each. -/
def GFW (ι : Type*) [Fintype ι] (k : ℕ) : Set (Matrix ι ι ℝ) :=
  {X | ∃ (r : ℕ) (v : Fin r → ι → ℝ), (∀ s, (Finset.univ.filter fun i => v s i ≠ 0).card ≤ k) ∧
    X = ∑ s, Matrix.vecMulVec (v s) (v s)}

/-- `TCP^k` over the index type `ι`, as `InTCP` of `Defs`. -/
def GInTCP (k : ℕ) (A B C : Matrix ι ι ℝ) : Prop :=
  ∃ (r : ℕ) (x y : Fin r → ι → ℂ),
    (∀ s, (Finset.univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) ∧
    (∀ i j, A i j = ∑ s, ‖x s i‖ ^ 2 * ‖y s j‖ ^ 2) ∧
    (∀ i j, (B i j : ℂ) = ∑ s, x s i * y s i * star (x s j * y s j)) ∧
    (∀ i j, (C i j : ℂ) = ∑ s, x s i * star (y s i) * star (x s j * star (y s j)))

theorem FW_eq_GFW (n k : ℕ) : FW n k = GFW (Fin n) k := rfl

theorem inTCP_iff {d k : ℕ} (T : DOCTriple d) : InTCP k T ↔ GInTCP k T.A T.B T.C := Iff.rfl


namespace ConeFacts

open Finset

omit [DecidableEq ι] in
/-- Used to build elements of `FW_k` from sums over other finite index types (Lemma 1.1(a),
`GFW_diagonal`). -/
theorem GFW_of_fintype {k : ℕ} {β : Type*} [Fintype β] (v : β → ι → ℝ)
    (hv : ∀ b, (univ.filter fun i => v b i ≠ 0).card ≤ k) :
    ∑ b, vecMulVec (v b) (v b) ∈ GFW ι k := by
  let e := Fintype.equivFin β
  exact ⟨Fintype.card β, fun s => v (e.symm s), fun s => hv _,
    (Equiv.sum_comp e.symm (fun b => vecMulVec (v b) (v b))).symm⟩

omit [DecidableEq ι] in
/-- Used to build elements of `TCP^k` from sums over other finite index types (Lemma 1.4(d),
`GInTCP_add`). -/
theorem GInTCP_of_fintype {k : ℕ} {A B C : Matrix ι ι ℝ} {β : Type*} [Fintype β]
    (x y : β → ι → ℂ) (hw : ∀ b, (univ.filter fun i => x b i ≠ 0 ∨ y b i ≠ 0).card ≤ k)
    (hA : ∀ i j, A i j = ∑ b, ‖x b i‖ ^ 2 * ‖y b j‖ ^ 2)
    (hB : ∀ i j, (B i j : ℂ) = ∑ b, x b i * y b i * star (x b j * y b j))
    (hC : ∀ i j, (C i j : ℂ) = ∑ b, x b i * star (y b i) * star (x b j * star (y b j))) :
    GInTCP k A B C := by
  let e := Fintype.equivFin β
  refine ⟨Fintype.card β, fun s => x (e.symm s), fun s => y (e.symm s), fun s => hw _,
    fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [hA]
    exact (Equiv.sum_comp e.symm (fun b => ‖x b i‖ ^ 2 * ‖y b j‖ ^ 2)).symm
  · rw [hB]
    exact (Equiv.sum_comp e.symm (fun b => x b i * y b i * star (x b j * y b j))).symm
  · rw [hC]
    exact (Equiv.sum_comp e.symm
      (fun b => x b i * star (y b i) * star (x b j * star (y b j)))).symm

omit [DecidableEq ι] [DecidableEq κ] in
/-- Needed for `GFW_reindex_iff` and `GInTCP_reindex_iff`. -/
theorem card_filter_equiv (e : ι ≃ κ) (p : ι → Prop) [DecidablePred p] :
    (univ.filter fun j => p (e.symm j)).card = (univ.filter p).card :=
  card_nbij' e.symm e (fun a ha => by simp_all) (fun a ha => by simp_all) (fun a _ => by simp)
    (fun a _ => by simp)

omit [DecidableEq ι] in
/-- Needed for `GFW_eq_supportCone`. -/
theorem ncard_setOf_ne (v : ι → ℝ) :
    {i | v i ≠ 0}.ncard = (univ.filter fun i => v i ≠ 0).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

omit [DecidableEq ι] in
/-- Needed for `fw_le_iff`. -/
theorem gfw_mono {k k' : ℕ} (h : k ≤ k') {X : Matrix ι ι ℝ} (hX : X ∈ GFW ι k) :
    X ∈ GFW ι k' := by
  obtain ⟨r, v, hv, rfl⟩ := hX
  exact ⟨r, v, fun s => (hv s).trans h, rfl⟩

omit [DecidableEq ι] in
/-- Needed for `tcpWidth_le_iff`. -/
theorem gintcp_mono {k k' : ℕ} (h : k ≤ k') {A B C : Matrix ι ι ℝ} (hT : GInTCP k A B C) :
    GInTCP k' A B C := by
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := hT
  exact ⟨r, x, y, fun s => (hw s).trans h, hA, hB, hC⟩

omit [DecidableEq ι] in
/-- The last step of Lemma 1.1(c) of the written proof. -/
theorem trace_mul_vecMulVec_self (T : Matrix ι ι ℝ) (v : ι → ℝ) :
    (T * vecMulVec v v).trace = v ⬝ᵥ T *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag, mul_apply, vecMulVec_apply, dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- One direction of Lemma 1.5(b) of the written proof, coherence part; the other direction
follows with `g⁻¹`. -/
theorem gfw_diag_congr {k : ℕ} {X : Matrix ι ι ℝ} (hX : X ∈ GFW ι k) (g : ι → ℝ)
    (hg : ∀ i, g i ≠ 0) : diagonal g * X * diagonal g ∈ GFW ι k := by
  obtain ⟨r, v, hv, rfl⟩ := hX
  refine ⟨r, fun s i => g i * v s i, fun s => ?_, ?_⟩
  · simpa [hg] using hv s
  · ext i j
    simp only [diagonal_mul, mul_diagonal, Matrix.sum_apply, vecMulVec_apply, mul_sum, sum_mul]
    exact sum_congr rfl fun s _ => by ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- One direction of `GFW_reindex_iff`. -/
theorem gfw_reindex {k : ℕ} (e : ι ≃ κ) {X : Matrix ι ι ℝ} (hX : X ∈ GFW ι k) :
    X.submatrix e.symm e.symm ∈ GFW κ k := by
  classical
  obtain ⟨r, v, hv, rfl⟩ := hX
  refine ⟨r, fun s j => v s (e.symm j), fun s => ?_, ?_⟩
  · rw [card_filter_equiv e (fun i => v s i ≠ 0)]
    exact hv s
  · ext i j
    simp [Matrix.sum_apply, vecMulVec_apply]

omit [DecidableEq ι] in
/-- Lemma 1.4(e) of the written proof, population part. -/
theorem norm_sqrt_mul_sq {c : ℝ} (hc : 0 ≤ c) (z : ℂ) :
    ‖(Real.sqrt c : ℂ) * z‖ ^ 2 = c * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg c), mul_pow,
    Real.sq_sqrt hc]

/-- One direction of Lemma 1.5(b) of the written proof; the other direction follows with
`g⁻¹`. -/
theorem gintcp_filter {k : ℕ} {A B C : Matrix ι ι ℝ} (h : GInTCP k A B C) (g : ι → ℝ)
    (hg : ∀ i, g i ≠ 0) :
    GInTCP k (A * diagonal fun j => g j ^ 2) (diagonal g * B * diagonal g)
      (diagonal g * C * diagonal g) := by
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := h
  have hg' : ∀ i, (g i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (hg i)
  have hst : ∀ i, star (g i : ℂ) = g i := fun i => Complex.conj_ofReal _
  refine ⟨r, x, fun s i => (g i : ℂ) * y s i, fun s => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_⟩
  · simpa [hg'] using hw s
  · rw [mul_diagonal, hA, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  · rw [mul_diagonal, diagonal_mul]
    push_cast
    rw [hB, mul_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [star_mul', hst]
    ring
  · rw [mul_diagonal, diagonal_mul]
    push_cast
    rw [hC, mul_sum, sum_mul]
    refine sum_congr rfl fun s _ => ?_
    simp only [star_mul', hst, star_star]
    ring

omit [DecidableEq ι] [DecidableEq κ] in
/-- One direction of `GInTCP_reindex_iff`. -/
theorem gintcp_reindex {k : ℕ} (e : ι ≃ κ) {A B C : Matrix ι ι ℝ} (h : GInTCP k A B C) :
    GInTCP k (A.submatrix e.symm e.symm) (B.submatrix e.symm e.symm)
      (C.submatrix e.symm e.symm) := by
  classical
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := h
  refine ⟨r, fun s j => x s (e.symm j), fun s j => y s (e.symm j), fun s => ?_,
    fun i j => hA _ _, fun i j => hB _ _, fun i j => hC _ _⟩
  rw [card_filter_equiv e (fun i => x s i ≠ 0 ∨ y s i ≠ 0)]
  exact hw s

end ConeFacts

open ConeFacts Finset

theorem fw_le_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : fw X ≤ k ↔ X ∈ FW n k := by
  exact iInf_le_coe_iff (fun k => X ∈ FW n k) (fun _ _ h hk => gfw_mono h hk) k

theorem tcpWidth_le_iff {d : ℕ} (T : DOCTriple d) (k : ℕ) : tcpWidth T ≤ k ↔ InTCP k T := by
  exact iInf_le_coe_iff (fun k => InTCP k T) (fun _ _ h hk => gintcp_mono h hk) k

theorem GFW_eq_supportCone (k : ℕ) :
    GFW ι k = supportCone {S : Set ι | S.ncard ≤ k} := by
  ext X
  constructor
  · rintro ⟨r, v, hv, rfl⟩
    exact ⟨r, v, fun s => by simpa [Set.mem_ofPred_eq, ncard_setOf_ne] using hv s, rfl⟩
  · rintro ⟨r, v, hv, rfl⟩
    refine ⟨r, v, fun s => ?_, rfl⟩
    have := hv s
    rw [Set.mem_ofPred_eq, ncard_setOf_ne] at this
    exact this

theorem GFW_mono {k k' : ℕ} (h : k ≤ k') : GFW ι k ⊆ GFW ι k' := by
  exact fun X hX => gfw_mono h hX

theorem GFW_zero_mem (k : ℕ) : (0 : Matrix ι ι ℝ) ∈ GFW ι k := by
  rw [GFW_eq_supportCone]
  exact ConeFacts.zero_mem _

theorem GFW_add_mem {k : ℕ} {X Y : Matrix ι ι ℝ} (hX : X ∈ GFW ι k) (hY : Y ∈ GFW ι k) :
    X + Y ∈ GFW ι k := by
  rw [GFW_eq_supportCone] at *
  exact ConeFacts.add_mem hX hY

theorem GFW_smul_mem {k : ℕ} {X : Matrix ι ι ℝ} (hX : X ∈ GFW ι k) {c : ℝ} (hc : 0 ≤ c) :
    c • X ∈ GFW ι k := by
  rw [GFW_eq_supportCone] at *
  exact ConeFacts.smul_mem hX hc

theorem GFW_smul_iff {k : ℕ} (X : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) :
    c • X ∈ GFW ι k ↔ X ∈ GFW ι k := by
  refine ⟨fun h => ?_, fun h => GFW_smul_mem h hc.le⟩
  have := GFW_smul_mem h (inv_nonneg.2 hc.le)
  rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this

theorem GFW_sum_mem {k : ℕ} {β : Type*} (s : Finset β) (X : β → Matrix ι ι ℝ)
    (hX : ∀ b ∈ s, X b ∈ GFW ι k) : ∑ b ∈ s, X b ∈ GFW ι k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using GFW_zero_mem k
  | insert b s hb ih =>
    rw [sum_insert hb]
    exact GFW_add_mem (hX b (mem_insert_self b s))
      (ih fun b' hb' => hX b' (mem_insert_of_mem hb'))

theorem GFW_vecMulVec {k : ℕ} (v : ι → ℝ) (hv : (Finset.univ.filter fun i => v i ≠ 0).card ≤ k) :
    Matrix.vecMulVec v v ∈ GFW ι k := by
  exact ⟨1, fun _ => v, fun _ => hv, by simp⟩

theorem GFW_diagonal (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) : diagonal g ∈ GFW ι 1 := by
  have : diagonal g = ∑ i, vecMulVec (Pi.single i (Real.sqrt (g i)))
      (Pi.single i (Real.sqrt (g i))) := by
    ext a b
    rw [Matrix.sum_apply, sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        simp [vecMulVec_apply, Real.mul_self_sqrt (hg a)]
      · simp [vecMulVec_apply, hab, Ne.symm hab]
    · intro c _ hca
      simp [vecMulVec_apply, Ne.symm hca]
    · simp
  rw [this]
  refine GFW_of_fintype _ fun i => (card_le_card fun j hj => ?_).trans (card_singleton i).le
  simp only [mem_filter, mem_univ, true_and] at hj
  rw [mem_singleton]
  by_contra h
  exact hj (Pi.single_eq_of_ne h _)

/-- A positive semidefinite matrix whose nonzero entries lie in `S × S` is in `FW_{|S|}`. -/
theorem GFW_of_posSemidef_support {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (S : Finset ι)
    (hS : ∀ i j, X i j ≠ 0 → i ∈ S) : X ∈ GFW ι S.card := by
  classical
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hX
  have hsymm : ∀ i j, X i j = X j i := fun i j => by
    simpa using hX.1.apply j i
  refine ⟨m, fun s j => if j ∈ S then v s j else 0, fun s => ?_, ?_⟩
  · refine card_le_card fun j hj => ?_
    simp only [mem_filter, mem_univ, true_and, ne_eq, ite_eq_right_iff, not_forall] at hj
    exact hj.1
  · ext i j
    have hX' : X i j = ∑ s, v s i * v s j := by
      rw [hv]
      simp [Matrix.sum_apply, vecMulVec_apply]
    simp only [Matrix.sum_apply, vecMulVec_apply]
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [hi, hj, hX']
      · have : X j i = 0 := by_contra fun h => hj (hS j i h)
        simp [hj, hsymm i j, this]
    · have : X i j = 0 := by_contra fun h => hi (hS i j h)
      simp [hi, this]

theorem GFW_of_posSemidef {X : Matrix ι ι ℝ} (hX : X.PosSemidef) :
    X ∈ GFW ι (Fintype.card ι) := by
  simpa using GFW_of_posSemidef_support hX univ (fun i _ _ => mem_univ i)

theorem GFW.posSemidef {k : ℕ} {X : Matrix ι ι ℝ} (hX : X ∈ GFW ι k) : X.PosSemidef := by
  obtain ⟨r, v, -, rfl⟩ := hX
  refine posSemidef_sum _ fun s _ => ?_
  simpa using posSemidef_vecMulVec_self_star (v s)

/-- Lemma 1.5(b) of the written proof, coherence part. -/
theorem GFW_diag_congr_iff {k : ℕ} (X : Matrix ι ι ℝ) (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    diagonal g * X * diagonal g ∈ GFW ι k ↔ X ∈ GFW ι k := by
  refine ⟨fun h => ?_, fun h => gfw_diag_congr h g fun i => (hg i).ne'⟩
  have := gfw_diag_congr h (fun i => (g i)⁻¹) fun i => inv_ne_zero (hg i).ne'
  convert this using 1
  ext i j
  simp only [diagonal_mul, mul_diagonal]
  field_simp [(hg i).ne', (hg j).ne']

theorem GFW_reindex_iff {k : ℕ} (e : ι ≃ κ) (X : Matrix ι ι ℝ) :
    X.submatrix e.symm e.symm ∈ GFW κ k ↔ X ∈ GFW ι k := by
  refine ⟨fun h => ?_, fun h => gfw_reindex e h⟩
  simpa using gfw_reindex e.symm h

/-- Lemma 1.1(b) of the written proof. -/
theorem isClosed_GFW (k : ℕ) : IsClosed (GFW ι k) := by
  rw [GFW_eq_supportCone]
  exact isClosed_supportCone _ fun S hS T hT => (Set.ncard_le_ncard hT (Set.toFinite S)).trans hS

/-- Lemma 1.1(a) of the written proof. -/
theorem re_gram_mem_GFW {k r : ℕ} (b : Fin r → ι → ℂ)
    (hb : ∀ s, (Finset.univ.filter fun i => b s i ≠ 0).card ≤ k) :
    (Matrix.of fun i j => (∑ s, b s i * star (b s j)).re) ∈ GFW ι k := by
  have : (Matrix.of fun i j => (∑ s, b s i * star (b s j)).re) =
      ∑ s, (vecMulVec (fun i => (b s i).re) (fun i => (b s i).re) +
        vecMulVec (fun i => (b s i).im) (fun i => (b s i).im)) := by
    ext i j
    simp only [of_apply, Complex.re_sum, Matrix.sum_apply, Matrix.add_apply, vecMulVec_apply]
    refine sum_congr rfl fun s _ => ?_
    simp [Complex.mul_re]
  rw [this]
  refine GFW_sum_mem _ _ fun s _ => GFW_add_mem (GFW_vecMulVec _ ?_) (GFW_vecMulVec _ ?_)
  · refine (card_le_card fun i hi => ?_).trans (hb s)
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun h => hi (by simp [h])
  · refine (card_le_card fun i hi => ?_).trans (hb s)
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact fun h => hi (by simp [h])

/-- Lemma 1.1(c) of the written proof. -/
theorem trace_mul_nonneg_of_GFW {k : ℕ} (T : Matrix ι ι ℝ)
    (hT : ∀ v : ι → ℝ, (Finset.univ.filter fun i => v i ≠ 0).card ≤ k → 0 ≤ v ⬝ᵥ T *ᵥ v)
    {Z : Matrix ι ι ℝ} (hZ : Z ∈ GFW ι k) : 0 ≤ (T * Z).trace := by
  obtain ⟨r, v, hv, rfl⟩ := hZ
  rw [mul_sum, trace_sum]
  exact sum_nonneg fun s _ => by
    rw [trace_mul_vecMulVec_self]
    exact hT _ (hv s)

/-! ## TCP cones -/

theorem GInTCP_mono {k k' : ℕ} (h : k ≤ k') {A B C : Matrix ι ι ℝ} (hT : GInTCP k A B C) :
    GInTCP k' A B C := by
  exact gintcp_mono h hT

theorem GInTCP_zero (k : ℕ) : GInTCP k (0 : Matrix ι ι ℝ) 0 0 := by
  exact ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, by simp, by simp, by simp⟩

theorem GInTCP_add {k : ℕ} {A B C A' B' C' : Matrix ι ι ℝ} (h : GInTCP k A B C)
    (h' : GInTCP k A' B' C') : GInTCP k (A + A') (B + B') (C + C') := by
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := h
  obtain ⟨r', x', y', hw', hA', hB', hC'⟩ := h'
  refine GInTCP_of_fintype (β := Fin r ⊕ Fin r') (Sum.elim x x') (Sum.elim y y')
    (fun b => ?_) (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
  · rcases b with s | s
    · exact hw s
    · exact hw' s
  · rw [Matrix.add_apply, hA, hA', Fintype.sum_sum_type]
    rfl
  · rw [Matrix.add_apply, Complex.ofReal_add, hB, hB', Fintype.sum_sum_type]
    rfl
  · rw [Matrix.add_apply, Complex.ofReal_add, hC, hC', Fintype.sum_sum_type]
    rfl

/-- Lemma 1.4(e) of the written proof. -/
theorem GInTCP_smul {k : ℕ} {A B C : Matrix ι ι ℝ} (h : GInTCP k A B C) {c : ℝ} (hc : 0 ≤ c) :
    GInTCP k (c • A) (c • B) (c • C) := by
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := h
  have hsq : (Real.sqrt c : ℂ) * (Real.sqrt c : ℂ) = c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  have hst : star (Real.sqrt c : ℂ) = Real.sqrt c := Complex.conj_ofReal _
  rcases hc.eq_or_lt with rfl | hc'
  · simpa using GInTCP_zero (ι := ι) k
  have hs : (Real.sqrt c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc').ne'
  refine ⟨r, fun s i => (Real.sqrt c : ℂ) * x s i, y, fun s => by simpa [hs] using hw s,
    fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [Matrix.smul_apply, hA, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [norm_sqrt_mul_sq hc]
    ring
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, hB, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [star_mul', hst]
    linear_combination -(x s i * y s i * star (x s j) * star (y s j)) * hsq
  · rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, hC, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [star_mul', hst]
    linear_combination -(x s i * star (y s i) * star (x s j) * star (star (y s j))) * hsq

/-- Lemma 1.5(b) of the written proof. -/
theorem GInTCP_filter_iff {k : ℕ} (A B C : Matrix ι ι ℝ) (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    GInTCP k (A * diagonal fun j => g j ^ 2) (diagonal g * B * diagonal g)
      (diagonal g * C * diagonal g) ↔ GInTCP k A B C := by
  refine ⟨fun h => ?_, fun h => gintcp_filter h g fun i => (hg i).ne'⟩
  have := gintcp_filter h (fun i => (g i)⁻¹) fun i => inv_ne_zero (hg i).ne'
  convert this using 1 <;> ext i j <;> simp only [diagonal_mul, mul_diagonal] <;>
    field_simp [(hg i).ne', (hg j).ne']

/-- Lemma 1.4(d) of the written proof. -/
theorem GInTCP_diag (N : Matrix ι ι ℝ) (hN : ∀ i j, 0 ≤ N i j) :
    GInTCP 2 N (diagonal fun i => N i i) (diagonal fun i => N i i) := by
  have hN' : ∀ i j, (Real.sqrt (N i j) : ℂ) * Real.sqrt (N i j) = N i j := fun i j => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hN i j)]
  refine GInTCP_of_fintype (β := ι × ι) (fun p => Pi.single p.1 (Real.sqrt (N p.1 p.2) : ℂ))
    (fun p => Pi.single p.2 1) (fun p => ?_) (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
  · refine (card_le_card fun l hl => ?_).trans (card_le_two (a := p.1) (b := p.2))
    simp only [mem_filter, mem_univ, true_and] at hl
    rw [mem_insert, mem_singleton]
    by_contra h
    push Not at h
    simp [Pi.single_eq_of_ne h.1, Pi.single_eq_of_ne h.2] at hl
  · rw [Fintype.sum_prod_type, sum_eq_single i, sum_eq_single j]
    · simp [Real.sq_sqrt (hN i j)]
    · intro b _ hb
      simp [Pi.single_eq_of_ne' hb]
    · simp
    · intro a _ ha
      refine sum_eq_zero fun b _ => ?_
      simp [Pi.single_eq_of_ne' ha]
    · simp
  · rw [Fintype.sum_prod_type, sum_eq_single i]
    · rw [sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp [hN']
        · simp [Pi.single_eq_of_ne' hij, diagonal_apply_ne _ hij]
      · intro b _ hb
        simp [Pi.single_eq_of_ne' hb]
      · simp
    · intro a _ ha
      refine sum_eq_zero fun b _ => ?_
      simp [Pi.single_eq_of_ne' ha]
    · simp
  · rw [Fintype.sum_prod_type, sum_eq_single i]
    · rw [sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp [hN']
        · simp [Pi.single_eq_of_ne' hij, diagonal_apply_ne _ hij]
      · intro b _ hb
        simp [Pi.single_eq_of_ne' hb]
      · simp
    · intro a _ ha
      refine sum_eq_zero fun b _ => ?_
      simp [Pi.single_eq_of_ne' ha]
    · simp

theorem GInTCP_reindex_iff {k : ℕ} (e : ι ≃ κ) (A B C : Matrix ι ι ℝ) :
    GInTCP k (A.submatrix e.symm e.symm) (B.submatrix e.symm e.symm) (C.submatrix e.symm e.symm) ↔
      GInTCP k A B C := by
  refine ⟨fun h => ?_, fun h => gintcp_reindex e h⟩
  simpa using gintcp_reindex e.symm h

theorem GInTCP.eq_zero_of_zero {A B C : Matrix ι ι ℝ} (h : GInTCP 0 A B C) : A = 0 := by
  obtain ⟨r, x, y, hw, hA, -, -⟩ := h
  have hx : ∀ s i, x s i = 0 := by
    intro s i
    have := (hw s)
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff] at this
    exact (by simpa using this (mem_univ i) : x s i = 0 ∧ y s i = 0).1
  ext i j
  rw [hA]
  simp [hx]

/-- Lemma 1.4(c) of the written proof (Carathéodory's theorem), with `5 d² + 1` atoms in place of
`3 d²`; `5 d²` is the dimension of
the real vector space of triples (a real matrix and two complex matrices). -/
theorem GInTCP.exists_few {k : ℕ} {A B C : Matrix ι ι ℝ} (h : GInTCP k A B C) :
    ∃ (r : ℕ) (x y : Fin r → ι → ℂ), r ≤ 5 * Fintype.card ι ^ 2 + 1 ∧
      (∀ s, (Finset.univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) ∧
      (∀ i j, A i j = ∑ s, ‖x s i‖ ^ 2 * ‖y s j‖ ^ 2) ∧
      (∀ i j, (B i j : ℂ) = ∑ s, x s i * y s i * star (x s j * y s j)) ∧
      (∀ i j, (C i j : ℂ) = ∑ s, x s i * star (y s i) * star (x s j * star (y s j))) := by
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := h
  obtain ⟨m, x', y', hm, hw', h1, h2, h3⟩ := tcp_exists_few x y hw
  exact ⟨m, x', y', hm, hw', fun i j => (hA i j).trans (h1 i j).symm,
    fun i j => (hB i j).trans (h2 i j).symm, fun i j => (hC i j).trans (h3 i j).symm⟩

end FactorWidthTwoPptChannelCompositions
