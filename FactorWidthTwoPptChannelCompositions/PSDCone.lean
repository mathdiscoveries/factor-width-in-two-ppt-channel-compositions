/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Field.Basic
public import FactorWidthTwoPptChannelCompositions.ConeFacts.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Cones of positive semidefinite matrices with prescribed supports

For a family `𝒮` of sets of indices, `supportCone 𝒮` is the set of finite sums of matrices
`v vᵀ` with real vectors `v` whose sets of nonzero coordinates lie in `𝒮`. Factor-width cones
and the cone `𝒦` of the written proof (Section 2.8) are of this kind. When `𝒮` is closed under
subsets the cone is closed (Lemma 1.1(b) of the written proof), and a symmetric matrix outside it
is separated from it by a symmetric matrix. Along the way the file shows that `supportCone 𝒮`
contains `0`, is closed under sums and nonnegative multiples, consists of symmetric matrices and
satisfies `0 ≤ X i i` and `2 |X i j| ≤ X i i + X j j`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The cone of finite sums `∑ s, v_s v_sᵀ` of real vectors `v_s` whose sets of nonzero
coordinates belong to `𝒮`. -/
def supportCone (𝒮 : Set (Set ι)) : Set (Matrix ι ι ℝ) :=
  {X | ∃ (r : ℕ) (v : Fin r → ι → ℝ), (∀ s, {i | v s i ≠ 0} ∈ 𝒮) ∧
    X = ∑ s, Matrix.vecMulVec (v s) (v s)}


namespace ConeFacts

open Finset

omit [DecidableEq ι] in
/-- Used for the normalization by the trace in the proof of Lemma 1.1(b). -/
theorem trace_vecMulVec_self (v : ι → ℝ) : (vecMulVec v v).trace = ∑ i, v i ^ 2 := by
  simp [Matrix.trace, vecMulVec_apply, sq]

omit [Fintype ι] [DecidableEq ι] in
/-- Needed for the cone property in Lemma 1.1(b) of the written proof. -/
theorem vecMulVec_smul_self (a : ℝ) (v : ι → ℝ) :
    vecMulVec (a • v) (a • v) = (a * a) • vecMulVec v v := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Needed for the cone property in Lemma 1.1(b) of the written proof. -/
theorem support_smul {a : ℝ} (ha : a ≠ 0) (v : ι → ℝ) :
    {i | (a • v) i ≠ 0} = {i | v i ≠ 0} := by
  ext i
  simp [ha]

omit [Fintype ι] [DecidableEq ι] in
/-- Part of the cone property in Lemma 1.1(b) of the written proof. -/
theorem zero_mem (𝒮 : Set (Set ι)) : (0 : Matrix ι ι ℝ) ∈ supportCone 𝒮 :=
  ⟨0, Fin.elim0, fun s => s.elim0, by simp⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Part of the cone property in Lemma 1.1(b) of the written proof. -/
theorem add_mem {𝒮 : Set (Set ι)} {X Y : Matrix ι ι ℝ} (hX : X ∈ supportCone 𝒮)
    (hY : Y ∈ supportCone 𝒮) : X + Y ∈ supportCone 𝒮 := by
  obtain ⟨r, v, hv, rfl⟩ := hX
  obtain ⟨r', v', hv', rfl⟩ := hY
  refine ⟨r + r', Fin.append v v', fun s => ?_, ?_⟩
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simpa using hv s
    · simpa using hv' s
  · rw [Fin.sum_univ_add]
    simp

omit [Fintype ι] [DecidableEq ι] in
/-- Part of the cone property in Lemma 1.1(b) of the written proof. -/
theorem smul_mem {𝒮 : Set (Set ι)} {X : Matrix ι ι ℝ} (hX : X ∈ supportCone 𝒮) {c : ℝ}
    (hc : 0 ≤ c) : c • X ∈ supportCone 𝒮 := by
  obtain ⟨r, v, hv, rfl⟩ := hX
  rcases hc.eq_or_lt with rfl | hc
  · simpa using zero_mem 𝒮
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  refine ⟨r, fun s => Real.sqrt c • v s, fun s => ?_, ?_⟩
  · rw [support_smul hs]
    exact hv s
  · rw [smul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [vecMulVec_smul_self, Real.mul_self_sqrt hc.le]

omit [Fintype ι] [DecidableEq ι] in
/-- Convexity in Lemma 1.1(b) of the written proof. -/
theorem convex (𝒮 : Set (Set ι)) : Convex ℝ (supportCone 𝒮) :=
  fun _ ha _ hb _ _ hs ht _ => add_mem (smul_mem ha hs) (smul_mem hb ht)

omit [Fintype ι] [DecidableEq ι] in
/-- Needed for the separation (`exists_separating`), to symmetrize the functional. -/
theorem transpose_eq {𝒮 : Set (Set ι)} {X : Matrix ι ι ℝ} (hX : X ∈ supportCone 𝒮) :
    Xᵀ = X := by
  obtain ⟨r, v, -, rfl⟩ := hX
  simp [transpose_sum]

omit [Fintype ι] [DecidableEq ι] in
/-- Used in the proof of Lemma 1.1(b) of the written proof: a limit of cone elements with trace
`0` is `0`. -/
theorem entry_bound {𝒮 : Set (Set ι)} {X : Matrix ι ι ℝ} (hX : X ∈ supportCone 𝒮) (i j : ι) :
    0 ≤ X i i ∧ 2 * |X i j| ≤ X i i + X j j := by
  obtain ⟨r, v, -, rfl⟩ := hX
  simp only [Matrix.sum_apply, vecMulVec_apply]
  refine ⟨sum_nonneg fun s _ => mul_self_nonneg _, ?_⟩
  calc 2 * |∑ s, v s i * v s j| ≤ 2 * ∑ s, |v s i * v s j| := by
        gcongr; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, v s i * v s i + ∑ s, v s j * v s j := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun s _ => ?_
        rw [abs_mul]
        nlinarith [sq_nonneg (|v s i| - |v s j|), sq_abs (v s i), sq_abs (v s j)]

omit [DecidableEq ι] in
/-- Used in the proof of Lemma 1.1(b) of the written proof. -/
theorem trace_nonneg {𝒮 : Set (Set ι)} {X : Matrix ι ι ℝ} (hX : X ∈ supportCone 𝒮) :
    0 ≤ X.trace :=
  sum_nonneg fun i _ => (entry_bound hX i i).1

omit [DecidableEq ι] in
/-- Carathéodory step in the proof of Lemma 1.1(b) of the written proof: a cone element of trace `1`
is a sum of a bounded number of generators. For a family closed under subsets this is used to show
that the elements of trace `1` form a compact set. -/
theorem exists_few_of_trace_eq_one {𝒮 : Set (Set ι)} {X : Matrix ι ι ℝ}
    (hX : X ∈ supportCone 𝒮) (h1 : X.trace = 1) :
    ∃ (m : ℕ) (v : Fin m → ι → ℝ), m ≤ Module.finrank ℝ (Matrix ι ι ℝ) + 1 ∧
      ((∀ s, {i | v s i ≠ 0} ∈ 𝒮) ∧ ∑ s, ∑ i, v s i ^ 2 = 1) ∧
      X = ∑ s, vecMulVec (v s) (v s) := by
  obtain ⟨r, v, hv, rfl⟩ := hX
  have hpos : ∀ u : ι → ℝ, {i | u i ≠ 0} ∈ 𝒮 →
      vecMulVec u u = 0 ∨ 0 < Matrix.traceLinearMap ι ℝ ℝ (vecMulVec u u) := by
    intro u _
    by_cases h : u = 0
    · left
      simp [h]
    · right
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [traceLinearMap_apply, trace_vecMulVec_self]
      exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hi).symm)
        (single_le_sum (f := fun i => u i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i))
  have hscale : ∀ u : ι → ℝ, {i | u i ≠ 0} ∈ 𝒮 → ∀ c : ℝ, 0 < c →
      ∃ b : ι → ℝ, {i | b i ≠ 0} ∈ 𝒮 ∧ vecMulVec b b = c • vecMulVec u u := by
    intro u hu c hc
    refine ⟨Real.sqrt c • u, ?_, ?_⟩
    · rw [support_smul (Real.sqrt_pos.2 hc).ne']
      exact hu
    · rw [vecMulVec_smul_self, Real.mul_self_sqrt hc.le]
  obtain ⟨m, b, hm, hb, hsum⟩ := exists_few_of_sum (fun u : ι → ℝ => vecMulVec u u)
    (fun u => {i | u i ≠ 0} ∈ 𝒮) (Matrix.traceLinearMap ι ℝ ℝ) hpos hscale v hv
  refine ⟨m, b, hm, ⟨hb, ?_⟩, hsum.symm⟩
  rw [← h1, ← hsum, trace_sum]
  simp only [trace_vecMulVec_self]

end ConeFacts

open ConeFacts Finset in
/-- Lemma 1.1(b) of the written proof, for any family closed under subsets. -/
theorem isClosed_supportCone (𝒮 : Set (Set ι)) (h𝒮 : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) :
    IsClosed (supportCone 𝒮) := by
  classical
  set K := supportCone 𝒮 with hK
  set N := Module.finrank ℝ (Matrix ι ι ℝ) + 1
  -- vectors with support in `𝒮`
  have hZ : IsClosed {u : ι → ℝ | {i | u i ≠ 0} ∈ 𝒮} := by
    have : {u : ι → ℝ | {i | u i ≠ 0} ∈ 𝒮} = ⋃ S ∈ 𝒮, {u | ∀ i, i ∉ S → u i = 0} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨_, h, fun i hi => by simpa using hi⟩
      · rintro ⟨S, hS, hu⟩
        exact h𝒮 S hS _ fun i hi => by_contra fun h => hi (hu i h)
    rw [this]
    refine (Set.toFinite 𝒮).isClosed_biUnion fun S _ => ?_
    rw [show {u : ι → ℝ | ∀ i, i ∉ S → u i = 0} = ⋂ i, ⋂ (_ : i ∉ S), {u | u i = 0} by
      ext; simp]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply i) continuous_const
  let V : (m : ℕ) → Set (Fin m → ι → ℝ) := fun m =>
    {v | (∀ s, {i | v s i ≠ 0} ∈ 𝒮) ∧ ∑ s, ∑ i, v s i ^ 2 = 1}
  have hV : ∀ m, IsCompact (V m) := by
    intro m
    have hcl : IsClosed (V m) := by
      have : V m = (⋂ s, (fun v : Fin m → ι → ℝ => v s) ⁻¹' {u | {i | u i ≠ 0} ∈ 𝒮}) ∩
          {v | ∑ s, ∑ i, v s i ^ 2 = 1} := by
        ext v
        simp [V]
      rw [this]
      exact (isClosed_iInter fun s => hZ.preimage (continuous_apply s)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset hcl fun v hv => ?_
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro s i
    have h1 : v s i ^ 2 ≤ 1 := by
      rw [← hv.2]
      exact (single_le_sum (f := fun i => v s i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
        (single_le_sum (f := fun s => ∑ i, v s i ^ 2)
          (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ s))
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  let C : Set (Matrix ι ι ℝ) :=
    ⋃ m ∈ Finset.range (N + 1), (fun v : Fin m → ι → ℝ => ∑ s, vecMulVec (v s) (v s)) '' V m
  have hC : IsCompact C := (Finset.range (N + 1)).isCompact_biUnion fun m _ =>
    (hV m).image (continuous_finsetSum _ fun s _ =>
      Continuous.matrix_vecMulVec (continuous_apply s) (continuous_apply s))
  have hCK : C ⊆ K := by
    intro Z hZ
    simp only [C, Set.mem_iUnion, Set.mem_image] at hZ
    obtain ⟨m, -, v, hv, rfl⟩ := hZ
    exact ⟨m, v, hv.1, rfl⟩
  have hKC : ∀ Z ∈ K, Z.trace = 1 → Z ∈ C := by
    intro Z hZ h1
    obtain ⟨m, v, hm, hv, rfl⟩ := exists_few_of_trace_eq_one hZ h1
    simp only [C, Set.mem_iUnion, Set.mem_image]
    exact ⟨m, Finset.mem_range.2 (by omega), v, hv, rfl⟩
  -- the entry bounds
  set Q : Set (Matrix ι ι ℝ) := {X | ∀ i j, 0 ≤ X i i ∧ 2 * |X i j| ≤ X i i + X j j}
  have hQ : IsClosed Q := by
    simp only [Q, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (isClosed_le continuous_const (continuous_id.matrix_elem i i)).inter
        (isClosed_le (continuous_const.mul (continuous_id.matrix_elem i j).abs)
          ((continuous_id.matrix_elem i i).add (continuous_id.matrix_elem j j)))
  refine isClosed_of_closure_subset fun X hX => ?_
  have hXQ : X ∈ Q := closure_minimal (fun Z hZ => entry_bound hZ) hQ hX
  by_cases h0 : X.trace = 0
  · have hd : ∀ i, X i i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hXQ i i).1).1 h0 i (mem_univ i)
      simpa using this
    have : X = 0 := by
      ext i j
      have := (hXQ i j).2
      rw [hd, hd] at this
      simpa using abs_nonpos_iff.1 (by linarith)
    rw [this]
    exact zero_mem 𝒮
  · let h : Matrix ι ι ℝ → Matrix ι ι ℝ := fun Z => (Z.trace)⁻¹ • Z
    have hcont : ContinuousAt h X :=
      ((continuous_id.matrix_trace).continuousAt.inv₀ h0).smul continuousAt_id
    have hmem := hcont.continuousWithinAt.mem_closure_image hX
    have hsub : h '' K ⊆ C ∪ {0} := by
      rintro _ ⟨Z, hZ, rfl⟩
      by_cases hz : Z.trace = 0
      · right
        simp [h, hz]
      · left
        refine hKC _ (smul_mem hZ (inv_nonneg.2 (trace_nonneg hZ))) ?_
        rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ hz]
    have hXC := closure_minimal hsub (hC.isClosed.union isClosed_singleton) hmem
    have htr : (h X).trace = 1 := by
      simp only [h]
      rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ h0]
    rcases hXC with hXC | hXC
    · have hXtr : 0 ≤ X.trace := sum_nonneg fun i _ => (hXQ i i).1
      have := smul_mem (hCK hXC) hXtr
      simp only [h, smul_smul, mul_inv_cancel₀ h0, one_smul] at this
      exact this
    · rw [Set.mem_singleton_iff] at hXC
      rw [hXC, trace_zero] at htr
      exact absurd htr zero_ne_one

/-- Separation of a symmetric matrix from a cone `supportCone 𝒮` (used in Lemma 2.8). -/
theorem exists_separating (𝒮 : Set (Set ι)) (h𝒮 : ∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮)
    (X : Matrix ι ι ℝ) (hXs : Xᵀ = X) (hX : X ∉ supportCone 𝒮) :
    ∃ W : Matrix ι ι ℝ, Wᵀ = W ∧ (∀ Z ∈ supportCone 𝒮, 0 ≤ (W * Z).trace) ∧
      (W * X).trace < 0 := by
  classical
  have : LocallyConvexSpace ℝ (Matrix ι ι ℝ) := Pi.locallyConvexSpace
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point (ConeFacts.convex 𝒮)
    (isClosed_supportCone 𝒮 h𝒮) hX
  have hu : 0 < u := by simpa using hfu 0 (ConeFacts.zero_mem 𝒮)
  have hneg : ∀ a ∈ supportCone 𝒮, f a ≤ 0 := by
    intro a ha
    by_contra hpos
    push Not at hpos
    have := hfu _ (ConeFacts.smul_mem ha (le_of_lt (by positivity : 0 < u / f a + 1)))
    rw [map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  set W₀ : Matrix ι ι ℝ := Matrix.of fun i j => -f (single j i 1) with hW₀
  have hW₀Z : ∀ Z : Matrix ι ι ℝ, (W₀ * Z).trace = -f Z := by
    intro Z
    conv_rhs => rw [matrix_eq_sum_single Z]
    simp only [map_sum]
    have hs : ∀ i j, f (single i j (Z i j)) = Z i j * f (single i j 1) := by
      intro i j
      rw [show single i j (Z i j) = Z i j • single i j (1 : ℝ) by simp, map_smul, smul_eq_mul]
    simp only [hs, Matrix.trace, Matrix.diag, mul_apply, hW₀, of_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsymm : ∀ Z : Matrix ι ι ℝ, Zᵀ = Z → (W₀ᵀ * Z).trace = (W₀ * Z).trace := by
    intro Z hZ
    rw [← trace_transpose, transpose_mul, transpose_transpose, hZ, trace_mul_comm]
  refine ⟨(1 / 2 : ℝ) • (W₀ + W₀ᵀ), ?_, fun Z hZ => ?_, ?_⟩
  · rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  · rw [smul_mul, add_mul, trace_smul, trace_add, hsymm Z (ConeFacts.transpose_eq hZ), hW₀Z]
    have := hneg Z hZ
    simp only [smul_eq_mul]
    linarith
  · rw [smul_mul, add_mul, trace_smul, trace_add, hsymm X hXs, hW₀Z]
    simp only [smul_eq_mul]
    linarith

end FactorWidthTwoPptChannelCompositions
