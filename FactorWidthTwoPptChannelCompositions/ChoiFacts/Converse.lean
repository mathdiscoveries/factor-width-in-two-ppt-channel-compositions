/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Choi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases

/-! # Lemma 1.2 in full, diagonal filters and the completely depolarizing channel

For a real DOC triple `T` (`IsRealDOC`) and every real `c`: the matrix
`choi (docMap T) - c • 1` is positive semidefinite if and only if `B - c • 1` is, and for all
`i ≠ j` the real matrix `!![A_ji, C_ji; C_ij, A_ij] - c • 1` is (Lemma 1.2(a) of the written
proof, there stated for `c ≥ 0`). For a real DOC triple, the Choi matrix and its partial transpose
are both positive semidefinite if and only if `A ≥ 0` entrywise, `B` and `C` are positive
semidefinite and `B_ij², C_ij² ≤ A_ij A_ji` for `i ≠ j` (Lemma 1.2(b)). For every triple, `docMap T`
preserves traces if and only if every column of `A` sums to `1` (Lemma 1.2(c)). For every real
vector `g` and `G = diag(g)`, the maps `Y ↦ Φ_T(G Y G)` and `Y ↦ G Φ_T(Y) G` are the DOC maps of
`(A G², G B G, G C G)` and `(G² A, G B G, G C G)` (Lemma 1.5(a)). The completely depolarizing
channel `Y ↦ Tr(Y) (1/d) I` is the DOC map of `(J/d, I/d, I/d)`, and its Choi matrix and the
partial transpose of it are both `(1/d) I`, and for every real `ε` the map of `mixDelta d ε T`
is `(1 - ε) Φ_T + ε Δ` (the remark after Lemma 1.2). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace ChoiFacts

open Matrix
open scoped ComplexOrder

/-! ## Real and complex positivity -/

/-- Passing between the real and the complex Choi matrix in Lemma 1.2(a) of the written
proof. -/
theorem posSemidef_map_ofReal_iff {n : Type*} [Fintype n] {M : Matrix n n ℝ} :
    (M.map ((↑) : ℝ → ℂ)).PosSemidef ↔ M.PosSemidef := by
  refine ⟨fun h => ?_, posSemidef_map_ofReal⟩
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    have := h.1.apply i j
    simp only [Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_inj] at this
    simpa [conjTranspose_apply] using this
  · have hx := h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
    have e : star (fun i => (x i : ℂ)) ⬝ᵥ (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) =
        ((star x ⬝ᵥ (M *ᵥ x) : ℝ) : ℂ) := by
      simp [dotProduct, mulVec, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [e] at hx
    exact Complex.zero_le_real.mp hx

/-- The quadratic form of a real `2 × 2` matrix, used for the blocks of Lemma 1.2(a) of the
written proof. -/
theorem dotProduct_mulVec_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = v 0 * (M 0 0 * v 0 + M 0 1 * v 1) + v 1 * (M 1 0 * v 0 + M 1 1 * v 1) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]

/-- The `2 × 2` criterion in the proof of Lemma 1.2(b) of the written proof, the direction
used. -/
theorem two_by_two_of_posSemidef {a b c c' : ℝ} (h : (!![a, c; c', b]).PosSemidef) :
    0 ≤ a ∧ 0 ≤ b ∧ c * c' ≤ a * b ∧ c = c' := by
  have hs : c = c' := by
    have := congrFun (congrFun h.1 1) 0
    simpa [conjTranspose_apply] using this
  subst hs
  have q : ∀ s t : ℝ, 0 ≤ a * s ^ 2 + b * t ^ 2 + 2 * c * s * t := by
    intro s t
    have := h.dotProduct_mulVec_nonneg ![s, t]
    simp only [star_trivial, dotProduct_mulVec_fin_two] at this
    simp at this
    nlinarith [this]
  have ha := q 1 0
  have hb := q 0 1
  refine ⟨by nlinarith, by nlinarith, ?_, rfl⟩
  rcases (show 0 ≤ a by nlinarith).eq_or_lt with ha0 | ha0
  · subst ha0
    have := q (-(b + 1)) c
    nlinarith [sq_nonneg c]
  · have := q c (-a)
    nlinarith

/-! ## The quadratic form of `choiR T - c • 1` -/

/-- The off-diagonal part of the quadratic form of `choiR T - c • 1` at `x`, at the index
`(i, k)`: `0` when `i = k`, and `x_ik (A_ki x_ik + C_ki x_ki) - c x_ik²` otherwise. -/
def offQ {d : ℕ} (T : DOCTriple d) (c : ℝ) (x : Fin d × Fin d → ℝ) (i k : Fin d) : ℝ :=
  if i = k then 0 else x (i, k) * (T.A k i * x (i, k) + T.C k i * x (k, i)) - c * x (i, k) ^ 2

/-- The direct-sum decomposition of the quadratic form in the proof of Lemma 1.2(a) of the
written proof. -/
theorem quad_choiR_sub {d : ℕ} (T : DOCTriple d) (hdiag : ∀ i, T.B i i = T.A i i) (c : ℝ)
    (x : Fin d × Fin d → ℝ) :
    x ⬝ᵥ ((choiR T - c • 1) *ᵥ x) =
      (fun l => x (l, l)) ⬝ᵥ ((T.B - c • 1) *ᵥ fun l => x (l, l)) +
        ∑ i, ∑ k, offQ T c x i k := by
  have hL : x ⬝ᵥ ((choiR T - c • 1) *ᵥ x) =
      ∑ i, ∑ k, x (i, k) * ((choiR T *ᵥ x) (i, k) - c * x (i, k)) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  have hR : (fun l => x (l, l)) ⬝ᵥ ((T.B - c • 1) *ᵥ fun l => x (l, l)) =
      ∑ k, x (k, k) * ((∑ l, T.B k l * x (l, l)) - c * x (k, k)) := by
    rw [sub_mulVec, smul_mulVec, one_mulVec]
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec]
  rw [hL, hR]
  have hpt : ∀ i k, x (i, k) * ((choiR T *ᵥ x) (i, k) - c * x (i, k)) =
      (if i = k then x (k, k) * ((∑ l, T.B k l * x (l, l)) - c * x (k, k)) else 0) +
        offQ T c x i k := by
    intro i k
    rw [choiR_mulVec T hdiag]
    by_cases h : i = k
    · subst h; simp [offQ]
    · simp only [h, ite_false, offQ, zero_add]; ring
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The quadratic form of the `2 × 2` block of the pair `(i, k)` (proof of Lemma 1.2(a) of the
written proof). -/
theorem quad_block {d : ℕ} (T : DOCTriple d) (hC : ∀ i j, T.C j i = T.C i j) (c : ℝ)
    (x : Fin d × Fin d → ℝ) {i k : Fin d} (hik : i ≠ k) :
    ![x (i, k), x (k, i)] ⬝ᵥ ((!![T.A k i, T.C k i; T.C i k, T.A i k] - c • 1) *ᵥ
      ![x (i, k), x (k, i)]) = offQ T c x i k + offQ T c x k i := by
  rw [dotProduct_mulVec_fin_two]
  simp [offQ, hik, Ne.symm hik, hC k i]
  ring

/-! ## Lemma 1.2(a) -/

/-- The Choi matrix of a real DOC triple is symmetric (Lemma 1.2(a) of the written proof). -/
theorem choiR_isHermitian {d : ℕ} {T : DOCTriple d} (hT : T.IsRealDOC) :
    (choiR T).IsHermitian := by
  obtain ⟨hBs, hCs, -⟩ := hT
  have hBs' : ∀ i j, T.B j i = T.B i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hBs i) j
  have hCs' : ∀ i j, T.C j i = T.C i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hCs i) j
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [conjTranspose_apply, star_trivial, choiR, Matrix.of_apply]
  by_cases hkl : l = k
  · subst hkl
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  · simp only [hkl, Ne.symm hkl, ite_false]
    congr 1
    · by_cases h : j = l ∧ i = k
      · simp [h, hBs']
      · simp only [h, ite_false]
        simp
        exact fun h1 h2 => absurd ⟨h2, h1⟩ h
    · by_cases h : j = k ∧ i = l
      · simp [h, hCs']
      · simp only [h, ite_false]
        simp
        exact fun h1 h2 => absurd ⟨h2, h1⟩ h

/-- Lemma 1.2(a) of the written proof for the real matrix `choiR T`, for every real `c`. -/
theorem choiR_sub_posSemidef_iff {d : ℕ} (T : DOCTriple d) (hT : T.IsRealDOC) (c : ℝ) :
    (choiR T - c • 1).PosSemidef ↔ (T.B - c • 1).PosSemidef ∧
      ∀ i j, i ≠ j → (!![T.A j i, T.C j i; T.C i j, T.A i j] - c • 1).PosSemidef := by
  have hJ := choiR_isHermitian hT
  obtain ⟨hBs, hCs, hdiag⟩ := hT
  have hdiag' : ∀ i, T.B i i = T.A i i := fun i => (hdiag i).1
  have hCs' : ∀ i j, T.C j i = T.C i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hCs i) j
  have hBh : T.B.IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hBs
  have hc1 : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    isHermitian_one.smul (IsSelfAdjoint.all c)
  have hblkH : ∀ i j, (!![T.A j i, T.C j i; T.C i j, T.A i j] - c • 1).IsHermitian := by
    intro i j
    refine IsHermitian.sub ?_ (isHermitian_one.smul (IsSelfAdjoint.all c))
    ext a b
    fin_cases a <;> fin_cases b <;> simp [conjTranspose_apply, hCs']
  have hoff0 : ∀ (x : Fin d × Fin d → ℝ) (i k : Fin d), x (i, k) = 0 → offQ T c x i k = 0 := by
    intro x i k h
    simp [offQ, h]
  constructor
  · intro h
    refine ⟨PosSemidef.of_dotProduct_mulVec_nonneg (hBh.sub hc1) fun w => ?_, fun i j hij => ?_⟩
    · set x : Fin d × Fin d → ℝ := fun p => if p.1 = p.2 then w p.1 else 0 with hx
      have hq := h.dotProduct_mulVec_nonneg x
      rw [star_trivial, quad_choiR_sub T hdiag' c x] at hq
      have hw : (fun l => x (l, l)) = w := by funext l; simp [hx]
      have hz : ∑ i, ∑ k, offQ T c x i k = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => by
          by_cases hik : i = k
          · simp [offQ, hik]
          · exact hoff0 x i k (by simp [hx, hik])
      rw [hw, hz, add_zero] at hq
      simpa using hq
    · refine PosSemidef.of_dotProduct_mulVec_nonneg (hblkH i j) fun v => ?_
      set x : Fin d × Fin d → ℝ := fun p =>
        if p = (i, j) then v 0 else if p = (j, i) then v 1 else 0 with hx
      have hq := h.dotProduct_mulVec_nonneg x
      rw [star_trivial, quad_choiR_sub T hdiag' c x] at hq
      have hw : (fun l => x (l, l)) = 0 := by
        funext l
        have h1 : (l, l) ≠ (i, j) := fun h => hij ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
        have h2 : (l, l) ≠ (j, i) := fun h => hij ((Prod.mk.inj h).2.symm.trans (Prod.mk.inj h).1)
        simp [hx, h1, h2]
      have hne : (i, j) ≠ (j, i) := fun h => hij (Prod.mk.inj h).1
      have hsum : ∑ a, ∑ b, offQ T c x a b = offQ T c x i j + offQ T c x j i := by
        rw [← Fintype.sum_prod_type' (f := fun a b => offQ T c x a b)]
        refine Fintype.sum_eq_add (i, j) (j, i) hne fun p hp => hoff0 x p.1 p.2 ?_
        simp [hx, hp.1, hp.2]
      rw [hw, hsum] at hq
      have hv : ![x (i, j), x (j, i)] = v := by
        ext a
        fin_cases a
        · simp [hx]
        · simp [hx, hne.symm]
      rw [← quad_block T hCs' c x hij, hv] at hq
      simpa using hq
  · rintro ⟨hB, hblk⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (hJ.sub (isHermitian_one.smul (IsSelfAdjoint.all c))) fun x => ?_
    rw [star_trivial, quad_choiR_sub T hdiag' c x]
    refine add_nonneg (by simpa using hB.dotProduct_mulVec_nonneg (fun l => x (l, l))) ?_
    have hsym : ∑ i, ∑ k, offQ T c x i k = ∑ i, ∑ k, offQ T c x k i := Finset.sum_comm
    have : 0 ≤ ∑ i, ∑ k, (offQ T c x i k + offQ T c x k i) := by
      refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
      by_cases hik : i = k
      · simp [offQ, hik]
      · rw [← quad_block T hCs' c x hik]
        simpa using (hblk i k hik).dotProduct_mulVec_nonneg ![x (i, k), x (k, i)]
    simp only [Finset.sum_add_distrib, ← hsym] at this
    linarith

/-- Lemma 1.2(a) of the written proof (there for `c ≥ 0`; here for every real `c`). -/
theorem choi_sub_posSemidef_iff {d : ℕ} (T : DOCTriple d) (hT : T.IsRealDOC) (c : ℝ) :
    (choi (docMap T) - (c : ℂ) • 1).PosSemidef ↔ (T.B - c • 1).PosSemidef ∧
      ∀ i j, i ≠ j → (!![T.A j i, T.C j i; T.C i j, T.A i j] - c • 1).PosSemidef := by
  have e : choi (docMap T) - (c : ℂ) • 1 = (choiR T - c • 1).map ((↑) : ℝ → ℂ) := by
    rw [choi_docMap_eq]
    ext p q
    by_cases h : p = q
    · simp [h]
    · simp [Matrix.one_apply_ne h]
  rw [e, posSemidef_map_ofReal_iff]
  exact choiR_sub_posSemidef_iff T hT c

/-! ## Lemma 1.2(b) and (c) -/

/-- Lemma 1.2(b) of the written proof. -/
theorem choi_ppt_iff {d : ℕ} (T : DOCTriple d) (hT : T.IsRealDOC) :
    ((choi (docMap T)).PosSemidef ∧ (partialTranspose (choi (docMap T))).PosSemidef) ↔
      ((∀ i j, 0 ≤ T.A i j) ∧ T.B.PosSemidef ∧ T.C.PosSemidef ∧
        ∀ i j, i ≠ j → T.B i j ^ 2 ≤ T.A i j * T.A j i ∧ T.C i j ^ 2 ≤ T.A i j * T.A j i) := by
  have h0 : ∀ S : DOCTriple d, S.IsRealDOC → ((choi (docMap S)).PosSemidef ↔
      S.B.PosSemidef ∧ ∀ i j, i ≠ j → (!![S.A j i, S.C j i; S.C i j, S.A i j]).PosSemidef) := by
    intro S hS
    simpa using choi_sub_posSemidef_iff S hS 0
  have hBs' : ∀ i j, T.B j i = T.B i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hT.1 i) j
  have hCs' : ∀ i j, T.C j i = T.C i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hT.2.1 i) j
  constructor
  · rintro ⟨h1, h2⟩
    rw [partialTranspose_choi T hT] at h2
    obtain ⟨hB, hBl⟩ := (h0 T hT).mp h1
    obtain ⟨hC, hCl⟩ := (h0 _ (isRealDOC_swap hT)).mp h2
    refine ⟨fun i j => ?_, hB, hC, fun i j hij => ⟨?_, ?_⟩⟩
    · by_cases hij : i = j
      · subst hij
        rw [← (hT.2.2 i).1]
        exact hB.diag_nonneg
      · exact (two_by_two_of_posSemidef (hBl i j hij)).2.1
    · have := (two_by_two_of_posSemidef (hCl i j hij)).2.2.1
      dsimp only at this
      rw [hBs' i j] at this
      nlinarith [this]
    · have := (two_by_two_of_posSemidef (hBl i j hij)).2.2.1
      rw [hCs' i j] at this
      nlinarith [this]
  · rintro ⟨hA, hB, hC, hBC⟩
    refine ⟨choi_posSemidef_of T hT hA hB fun i j h => (hBC i j h).2, ?_⟩
    rw [partialTranspose_choi T hT]
    exact choi_posSemidef_of _ (isRealDOC_swap hT) hA hC fun i j h => (hBC i j h).1

/-- Lemma 1.2(c) of the written proof. -/
theorem trace_docMap_iff {d : ℕ} (T : DOCTriple d) :
    (∀ Y, (docMap T Y).trace = Y.trace) ↔ ∀ i, ∑ k, T.A k i = 1 := by
  refine ⟨fun h i => ?_, fun h => trace_docMap_of_colSum T h⟩
  have := h (Matrix.single i i 1)
  simp only [Matrix.trace, Matrix.diag, docMap, Matrix.of_apply, ite_true,
    Matrix.single_apply, and_self] at this
  simp only [mul_ite, mul_one, mul_zero, Finset.mem_univ, ite_true,
    Finset.sum_ite_eq] at this
  exact_mod_cast this

/-! ## Lemma 1.5(a) -/

/-- Lemma 1.5(a) of the written proof, the filter applied before the map. -/
theorem docMap_diagonal_conj {d : ℕ} (T : DOCTriple d) (g : Fin d → ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    docMap T (diagonal (fun i => (g i : ℂ)) * Y * diagonal (fun i => (g i : ℂ))) =
      docMap ⟨T.A * diagonal (fun i => g i ^ 2), diagonal g * T.B * diagonal g,
        diagonal g * T.C * diagonal g⟩ Y := by
  ext i j
  simp only [docMap, Matrix.of_apply, mul_diagonal, diagonal_mul]
  split_ifs
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · push_cast
    ring

/-- Lemma 1.5(a) of the written proof, the filter applied after the map. -/
theorem diagonal_conj_docMap {d : ℕ} (T : DOCTriple d) (g : Fin d → ℝ)
    (Y : Matrix (Fin d) (Fin d) ℂ) :
    diagonal (fun i => (g i : ℂ)) * docMap T Y * diagonal (fun i => (g i : ℂ)) =
      docMap ⟨diagonal (fun i => g i ^ 2) * T.A, diagonal g * T.B * diagonal g,
        diagonal g * T.C * diagonal g⟩ Y := by
  ext i j
  simp only [docMap, Matrix.of_apply, mul_diagonal, diagonal_mul]
  split_ifs with h
  · subst h
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · push_cast
    ring

/-! ## The completely depolarizing channel -/

/-- The triple `(J/d, I/d, I/d)` of the completely depolarizing channel: every entry of the
population matrix is `1/d`, and both coherence matrices are `1/d` times the identity. -/
noncomputable def deltaTriple (d : ℕ) : DOCTriple d :=
  ⟨(1 / (d : ℝ)) • Matrix.of (fun _ _ => 1), (1 / (d : ℝ)) • 1, (1 / (d : ℝ)) • 1⟩

/-- The remark after Lemma 1.2 of the written proof: the map of `(J/d, I/d, I/d)`. -/
theorem docMap_deltaTriple (d : ℕ) :
    docMap (deltaTriple d) =
      fun Y => Y.trace • ((1 / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  funext Y
  ext i j
  simp only [docMap, deltaTriple, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  split_ifs with h
  · simp only [mul_one, Matrix.trace, Matrix.diag, ← Finset.mul_sum]
    push_cast
    ring
  · simp

/-- The remark after Lemma 1.2 of the written proof: the Choi matrix of `Δ`. -/
theorem choi_deltaTriple (d : ℕ) :
    choi (docMap (deltaTriple d)) =
      (1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  rw [docMap_deltaTriple]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [choi, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, Matrix.trace]

/-- The remark after Lemma 1.2 of the written proof: the partial transpose of the Choi matrix
of `Δ`. -/
theorem partialTranspose_choi_deltaTriple (d : ℕ) :
    partialTranspose (choi (docMap (deltaTriple d))) =
      (1 / (d : ℂ)) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  rw [choi_deltaTriple]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [partialTranspose, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  by_cases hij : i = j <;> by_cases hkl : k = l <;> simp [hij, hkl, eq_comm]

/-- The remark after Lemma 1.2 of the written proof: the map of the mixture `mixDelta d ε T` is
`(1 - ε) Φ_T + ε Δ`. -/
theorem docMap_mixDelta {d : ℕ} (ε : ℝ) (T : DOCTriple d) (Y : Matrix (Fin d) (Fin d) ℂ) :
    docMap (mixDelta d ε T) Y =
      ((1 - ε : ℝ) : ℂ) • docMap T Y + (ε : ℂ) • docMap (deltaTriple d) Y := by
  ext i j
  simp only [docMap, mixDelta, deltaTriple, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs with h
  · simp only [mul_one, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · push_cast
    ring

end ChoiFacts
end FactorWidthTwoPptChannelCompositions
