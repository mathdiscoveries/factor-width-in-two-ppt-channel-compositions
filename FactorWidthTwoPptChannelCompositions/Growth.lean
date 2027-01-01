/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Choi
public import FactorWidthTwoPptChannelCompositions.ChoiFacts.Converse
public import FactorWidthTwoPptChannelCompositions.Cones
public import Mathlib.Data.Matrix.Block

/-! # Linear growth of the TCP width

The proof of the corollary on linear growth. Its parts are:

* `inTCP_of_isEntanglementBreaking`: if the map of a real DOC triple of order `d` in the symmetric
  convention is entanglement breaking, then the triple is a finite sum of atoms, all of width at
  most `d`;
* `fw_allOnes`: the all-ones matrix of order `k` has factor width `k`;
* `padTriple`: the direct sum of all three matrices of a triple with an identity block. It keeps
  the real symmetric convention. For a triple in this convention whose map is PPT, the map of the
  direct sum is PPT, and it is a channel if the map of the triple is one. For all triples the
  direct sum commutes with the composition, keeps finite sums of atoms, and does not lower the
  TCP width;
* `growth_of_encoding`: the two statements of the corollary, for every integer `m ≥ 3` that has
  the encoding property. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Growth

open Matrix
open scoped ComplexOrder

/-! ## Entanglement breaking gives a sum of atoms -/

/-- The composition of two triples in the real symmetric convention is in this convention. -/
theorem isRealDOC_comp {d : ℕ} {T S : DOCTriple d} (hT : T.IsRealDOC) (hS : S.IsRealDOC) :
    (T.comp S).IsRealDOC := by
  have hTB : ∀ i j, T.B j i = T.B i j := fun i j => hT.1.apply i j
  have hTC : ∀ i j, T.C j i = T.C i j := fun i j => hT.2.1.apply i j
  have hSB : ∀ i j, S.B j i = S.B i j := fun i j => hS.1.apply i j
  have hSC : ∀ i j, S.C j i = S.C i j := fun i j => hS.2.1.apply i j
  refine ⟨?_, ?_, fun i => by simp [DOCTriple.comp]⟩
  · refine IsSymm.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; rfl
    · simp [DOCTriple.comp, hij, Ne.symm hij, hTB i j, hTC i j, hSB i j, hSC i j]
  · refine IsSymm.ext fun i j => ?_
    by_cases hij : i = j
    · subst hij; rfl
    · simp [DOCTriple.comp, hij, Ne.symm hij, hTB i j, hTC i j, hSB i j, hSC i j]

/-- If the map of a real DOC triple of order `d` in the symmetric convention is entanglement
breaking, then the triple is a finite sum of atoms of width at most `d`. A product vector `u ⊗ v`
of a decomposition of the Choi matrix gives the atom `a(v, u)`. -/
theorem inTCP_of_isEntanglementBreaking {d : ℕ} (T : DOCTriple d) (hT : T.IsRealDOC)
    (h : IsEntanglementBreaking (docMap T)) : InTCP d T := by
  obtain ⟨r, u, v, huv⟩ := h
  rw [ChoiFacts.choi_docMap_eq] at huv
  have key : ∀ i k j l, (ChoiFacts.choiR T (i, k) (j, l) : ℂ) =
      ∑ s, u s i * v s k * star (u s j * v s l) := by
    intro i k j l
    have := congrFun (congrFun huv (i, k)) (j, l)
    rw [Matrix.map_apply, Matrix.sum_apply] at this
    rw [this]
    exact Finset.sum_congr rfl fun s _ => by simp [vecMulVec_apply]
  have hA : ∀ i j, (T.A i j : ℂ) = ∑ s, u s j * v s i * star (u s j * v s i) := by
    intro i j
    rw [← key]
    simp [ChoiFacts.choiR]
  refine ⟨r, v, u, fun s => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · have : (T.A i j : ℂ) = ((∑ s, ‖v s i‖ ^ 2 * ‖u s j‖ ^ 2 : ℝ) : ℂ) := by
      rw [hA, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Complex.star_def, Complex.mul_conj']
      push_cast [norm_mul]
      ring
    exact_mod_cast this
  · by_cases hij : i = j
    · subst hij
      rw [(hT.2.2 i).1, hA]
      exact Finset.sum_congr rfl fun s _ => by simp only [star_mul']; ring
    · have := key i i j j
      simp only [ChoiFacts.choiR, Matrix.of_apply, hij, ite_false, and_self, ite_true,
        false_and, add_zero] at this
      rw [this]
      exact Finset.sum_congr rfl fun s _ => by simp only [star_mul']; ring
  · by_cases hij : i = j
    · subst hij
      rw [(hT.2.2 i).2, hA]
      exact Finset.sum_congr rfl fun s _ => by simp only [star_mul', star_star]; ring
    · have := key j i i j
      simp only [ChoiFacts.choiR, Matrix.of_apply, hij, Ne.symm hij, ite_false, and_self, ite_true,
        zero_add] at this
      rw [this]
      exact Finset.sum_congr rfl fun s _ => by simp only [star_mul', star_star]; ring

/-- A real DOC triple of order `d` in the symmetric convention whose map is entanglement breaking
has TCP width at most `d`. -/
theorem tcpWidth_le_of_isEntanglementBreaking {d : ℕ} (T : DOCTriple d) (hT : T.IsRealDOC)
    (h : IsEntanglementBreaking (docMap T)) : tcpWidth T ≤ d :=
  (tcpWidth_le_iff T d).2 (inTCP_of_isEntanglementBreaking T hT h)

/-! ## The all-ones matrix -/

/-- The all-ones matrix is positive semidefinite. -/
theorem allOnes_posSemidef (k : ℕ) :
    (Matrix.of fun _ _ => 1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef := by
  have h : (Matrix.of fun _ _ => 1 : Matrix (Fin k) (Fin k) ℝ) =
      vecMulVec (fun _ => 1) (star fun _ => 1) := by
    ext i j; simp [vecMulVec_apply]
  rw [h]
  exact posSemidef_vecMulVec_self_star _

/-- The all-ones matrix of order `k` has factor width `k`: every vector of a decomposition is
constant. -/
theorem fw_allOnes (k : ℕ) : fw (Matrix.of fun _ _ => 1 : Matrix (Fin k) (Fin k) ℝ) = k := by
  refine le_antisymm ((fw_le_iff _ k).2 ?_) (le_iInf₂ fun l hl => ?_)
  · have := GFW_of_posSemidef (allOnes_posSemidef k)
    rwa [Fintype.card_fin] at this
  · obtain ⟨r, v, hv, he⟩ := hl
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hent : ∀ i j, ∑ s, v s i * v s j = 1 := fun i j => by
      have := congrFun (congrFun he i) j
      rw [Matrix.sum_apply] at this
      simpa [vecMulVec_apply] using this.symm
    have hconst : ∀ s i j, v s i = v s j := by
      intro s i j
      have h0 : ∑ s, (v s i - v s j) ^ 2 = 0 := by
        have : ∑ s, (v s i - v s j) ^ 2 =
            ∑ s, v s i * v s i - 2 * ∑ s, v s i * v s j + ∑ s, v s j * v s j := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [this, hent, hent, hent]; norm_num
      have := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg (v s i - v s j)).1 h0 s
        (Finset.mem_univ s)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    obtain ⟨s, hs⟩ : ∃ s, v s ⟨0, hk⟩ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have := hent ⟨0, hk⟩ ⟨0, hk⟩
      simp [hcon] at this
    have hall : (Finset.univ.filter fun i => v s i ≠ 0) = Finset.univ :=
      Finset.filter_true_of_mem fun i _ => by rw [hconst s i ⟨0, hk⟩]; exact hs
    have := hv s
    rw [hall, Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this

/-! ## Direct sum with an identity block -/

/-- The direct sum `M ⊕ I` of order `n + e`. -/
def pad {n : ℕ} (e : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + e)) (Fin (n + e)) ℝ :=
  (fromBlocks M 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

/-- The triple `(A ⊕ I, B ⊕ I, C ⊕ I)`. -/
def padTriple {n : ℕ} (e : ℕ) (T : DOCTriple n) : DOCTriple (n + e) :=
  ⟨pad e T.A, pad e T.B, pad e T.C⟩

variable {n e : ℕ}

theorem pad_ll (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    pad e M (Fin.castAdd e i) (Fin.castAdd e j) = M i j := by simp [pad]

theorem pad_lr (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (j : Fin e) :
    pad e M (Fin.castAdd e i) (Fin.natAdd n j) = 0 := by simp [pad]

theorem pad_rl (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin e) (j : Fin n) :
    pad e M (Fin.natAdd n i) (Fin.castAdd e j) = 0 := by simp [pad]

theorem pad_rr (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin e) :
    pad e M (Fin.natAdd n i) (Fin.natAdd n j) = (1 : Matrix (Fin e) (Fin e) ℝ) i j := by
  simp [pad]

theorem pad_isSymm {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) : (pad e M).IsSymm :=
  (IsSymm.fromBlocks hM (by simp) isSymm_one).submatrix _

theorem pad_mul (M N : Matrix (Fin n) (Fin n) ℝ) : pad e M * pad e N = pad e (M * N) := by
  rw [pad, pad, submatrix_mul_equiv, fromBlocks_multiply]
  simp [pad]

theorem pad_posSemidef {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) :
    (pad e M).PosSemidef := by
  refine PosSemidef.submatrix ?_ _
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (IsHermitian.fromBlocks hM.isHermitian (by simp) isHermitian_one) fun x => ?_
  have h1 := hM.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have h2 : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) := dotProduct_star_self_nonneg _
  rw [fromBlocks_mulVec]
  simp only [dotProduct, Fintype.sum_sum_type, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply, zero_mulVec, one_mulVec, add_zero, zero_add] at h1 h2 ⊢
  exact add_nonneg h1 h2

/-- The identity block keeps the real symmetric convention. -/
theorem padTriple_isRealDOC {T : DOCTriple n} (hT : T.IsRealDOC) :
    (padTriple e T).IsRealDOC := by
  refine ⟨pad_isSymm hT.1, pad_isSymm hT.2.1, fun i => ?_⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [padTriple, pad_ll]; exact hT.2.2 i
  · simp only [padTriple, pad_rr, and_self]

/-- The identity block commutes with the composition of triples. -/
theorem padTriple_comp (T S : DOCTriple n) :
    (padTriple e T).comp (padTriple e S) = padTriple e (T.comp S) := by
  have hne : ∀ (i : Fin n) (j : Fin e), Fin.castAdd e i ≠ Fin.natAdd n j := fun i j h => by
    have := congrArg Fin.val h
    simp at this
    omega
  simp only [DOCTriple.comp, padTriple, pad_mul]
  congr 1
  · ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [pad_ll]
    · simp [pad_lr, pad_rl, hne]
    · simp [pad_lr, pad_rl, (hne _ _).symm]
    · by_cases hij : i = j
      · subst hij; simp [pad_rr]
      · simp [pad_rr, hij, Matrix.one_apply_ne]
  · ext i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp [pad_ll]
    · simp [pad_lr, pad_rl, hne]
    · simp [pad_lr, pad_rl, (hne _ _).symm]
    · by_cases hij : i = j
      · subst hij; simp [pad_rr]
      · simp [pad_rr, hij, Matrix.one_apply_ne]

/-- The identity block keeps PPT for triples in the real symmetric convention. -/
theorem padTriple_isPPT {T : DOCTriple n} (hT : T.IsRealDOC) (h : IsPPT (docMap T)) :
    IsPPT (docMap (padTriple e T)) := by
  obtain ⟨hA, hB, hC, hBC⟩ := (ChoiFacts.choi_ppt_iff T hT).1 h
  refine (ChoiFacts.choi_ppt_iff _ (padTriple_isRealDOC hT)).2
    ⟨fun i j => ?_, pad_posSemidef hB, pad_posSemidef hC, fun i j => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [padTriple, pad_ll]; exact hA i j
    · simp only [padTriple, pad_lr, le_refl]
    · simp only [padTriple, pad_rl, le_refl]
    · simp only [padTriple, pad_rr, Matrix.one_apply]; split_ifs <;> norm_num
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij
    · simp only [padTriple, pad_ll]
      exact hBC i j fun h => hij (h ▸ rfl)
    · simp [padTriple, pad_lr, pad_rl]
    · simp [padTriple, pad_lr, pad_rl]
    · have h' : i ≠ j := fun h => hij (h ▸ rfl)
      simp [padTriple, pad_rr, h', h'.symm]

/-- The identity block keeps PPT channels in the real symmetric convention. -/
theorem padTriple_isChannel {T : DOCTriple n} (hT : T.IsRealDOC) (h : IsPPT (docMap T))
    (hc : IsChannel (docMap T)) : IsChannel (docMap (padTriple e T)) := by
  refine ⟨(padTriple_isPPT hT h).1, (ChoiFacts.trace_docMap_iff _).2 fun j => ?_⟩
  have hcol := (ChoiFacts.trace_docMap_iff T).1 hc.2
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [padTriple, Fin.sum_univ_add, pad_ll, pad_rl, hcol j, Finset.sum_const_zero, add_zero]
  · simp only [padTriple, Fin.sum_univ_add, pad_lr, pad_rr, Finset.sum_const_zero, zero_add]
    simp [Matrix.one_apply]

/-- The identity block keeps finite sums of atoms: the added part is a sum of atoms
`a(e_i, e_i)`. -/
theorem inTCP_padTriple {k : ℕ} {T : DOCTriple n} (h : InTCP k T) :
    InTCP (max k 2) (padTriple e T) := by
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := h
  have h1 : GInTCP (max k 2) (fromBlocks T.A 0 0 (0 : Matrix (Fin e) (Fin e) ℝ))
      (fromBlocks T.B 0 0 0) (fromBlocks T.C 0 0 0) := by
    refine GInTCP_mono (le_max_left k 2)
      ⟨r, fun s => Sum.elim (x s) 0, fun s => Sum.elim (y s) 0, fun s => ?_, ?_, ?_, ?_⟩
    · refine le_trans (le_of_eq ?_) (hw s)
      rw [← Finset.card_map (f := Function.Embedding.inl (α := Fin n) (β := Fin e))]
      congr 1
      ext i
      rcases i with i | i <;> simp
    all_goals
      rintro (i | i) (j | j)
      · simp [hA, hB, hC]
      all_goals simp
  have h2 : GInTCP (max k 2) (fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0
      (1 : Matrix (Fin e) (Fin e) ℝ)) (fromBlocks 0 0 0 1) (fromBlocks 0 0 0 1) := by
    have hd := GInTCP_diag (fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0
      (1 : Matrix (Fin e) (Fin e) ℝ)) (by
        rintro (i | i) (j | j) <;> simp [Matrix.one_apply]
        split_ifs <;> norm_num)
    have he : (diagonal fun i => (fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0
        (1 : Matrix (Fin e) (Fin e) ℝ)) i i) = fromBlocks 0 0 0 1 := by
      ext (i | i) (j | j) <;> simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [he] at hd
    exact GInTCP_mono (le_max_right k 2) hd
  have h3 := GInTCP_add h1 h2
  simp only [fromBlocks_add, add_zero, zero_add] at h3
  exact (GInTCP_reindex_iff finSumFinEquiv _ _ _).2 h3

/-- Restricting the vectors of the atoms to the first `n` coordinates gives a decomposition of
the original triple. -/
theorem inTCP_of_padTriple {k : ℕ} {T : DOCTriple n} (h : InTCP k (padTriple e T)) :
    InTCP k T := by
  obtain ⟨r, x, y, hw, hA, hB, hC⟩ := h
  refine ⟨r, fun s i => x s (Fin.castAdd e i), fun s i => y s (Fin.castAdd e i), fun s => ?_,
    fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine le_trans ?_ (hw s)
    rw [← Finset.card_map (Fin.castAddEmb e)]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    simpa using hj
  · rw [← hA]; exact (pad_ll _ i j).symm
  · rw [← hB]; exact congrArg _ (pad_ll _ i j).symm
  · rw [← hC]; exact congrArg _ (pad_ll _ i j).symm

/-- The identity block does not lower the TCP width. -/
theorem tcpWidth_le_padTriple (T : DOCTriple n) : tcpWidth T ≤ tcpWidth (padTriple e T) :=
  le_iInf₂ fun k hk => (tcpWidth_le_iff T k).2 (inTCP_of_padTriple hk)

/-- The identity block keeps an entanglement-breaking composition. -/
theorem padTriple_comp_isEntanglementBreaking {T S : DOCTriple n} (hT : T.IsRealDOC)
    (hS : S.IsRealDOC) (h : IsEntanglementBreaking (docMap T ∘ docMap S)) :
    IsEntanglementBreaking (docMap (padTriple e T) ∘ docMap (padTriple e S)) := by
  rw [← docMap_comp_eq] at h ⊢
  rw [padTriple_comp]
  exact isEntanglementBreaking_of_inTCP _
    (inTCP_padTriple (inTCP_of_isEntanglementBreaking _ (isRealDOC_comp hT hS) h))

/-! ## The corollary -/

/-- The width of the zero triple is one of the widths, so there is one for every order. -/
theorem compWidths_nonempty (d : ℕ) : (compWidths d).Nonempty := by
  have h0 : (DOCTriple.mk 0 0 0 : DOCTriple d).IsRealDOC :=
    ⟨isSymm_zero, isSymm_zero, fun _ => ⟨rfl, rfl⟩⟩
  have hp : IsPPT (docMap (DOCTriple.mk 0 0 0 : DOCTriple d)) :=
    (ChoiFacts.choi_ppt_iff _ h0).2 ⟨fun _ _ => le_rfl, PosSemidef.zero, PosSemidef.zero,
      fun _ _ _ => by simp⟩
  have hc : (DOCTriple.mk 0 0 0 : DOCTriple d).comp (DOCTriple.mk 0 0 0) =
      DOCTriple.mk 0 0 0 := by
    simp only [DOCTriple.comp, zero_mul]
    congr 1 <;> ext i j <;> simp
  refine ⟨_, _, _, h0, h0, hp, hp, ?_, rfl⟩
  rw [← docMap_comp_eq, hc]
  exact isEntanglementBreaking_of_inTCP (k := 0) _ (GInTCP_zero 0)

/-- An entanglement-breaking composition of two PPT real DOC maps of order `d` has TCP width at
most `d`. -/
theorem le_of_mem_compWidths {d : ℕ} {w : ℕ∞} (hw : w ∈ compWidths d) : w ≤ d := by
  obtain ⟨T, S, hT, hS, -, -, hE, rfl⟩ := hw
  rw [← docMap_comp_eq] at hE
  exact tcpWidth_le_of_isEntanglementBreaking _ (isRealDOC_comp hT hS) hE

/-- For every order `d` one of the widths is the largest, and it is at most `d`. -/
theorem exists_isGreatest_compWidths (d : ℕ) :
    ∃ w : ℕ, IsGreatest (compWidths d) (w : ℕ∞) ∧ w ≤ d := by
  have hne : {w : ℕ | (w : ℕ∞) ∈ compWidths d}.Nonempty := by
    obtain ⟨w, hw⟩ := compWidths_nonempty d
    lift w to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top d) (le_of_mem_compWidths hw)
    exact ⟨w, hw⟩
  have hb : ∀ w ∈ {w : ℕ | (w : ℕ∞) ∈ compWidths d}, w ≤ d := fun w hw => by
    exact_mod_cast le_of_mem_compWidths hw
  have hmem := Nat.sSup_mem hne ⟨d, hb⟩
  refine ⟨_, ⟨hmem, fun v hv => ?_⟩, hb _ hmem⟩
  lift v to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top d) (le_of_mem_compWidths hv)
  exact_mod_cast le_csSup (⟨d, hb⟩ : BddAbove {w : ℕ | (w : ℕ∞) ∈ compWidths d}) hv

/-- The corollary on linear growth, for every integer `m ≥ 3` that has the property of
`encoding`. -/
theorem growth_of_encoding {m : ℕ} (hm : 3 ≤ m)
    (henc : ∀ n : ℕ, 1 ≤ n → ∀ X : Matrix (Fin n) (Fin n) ℝ, X.PosSemidef →
      ∃ T₁ T₂ : DOCTriple (2 * m * n), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
        IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
        IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
        IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
        fw T₁.B ≤ m ∧ fw T₁.C ≤ m ∧ fw T₂.B ≤ m ∧ fw T₂.C ≤ m ∧
        fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧
        fw X ≤ tcpWidth (T₁.comp T₂) ∧ tcpWidth (T₁.comp T₂) ≤ max (m : ℕ∞) (fw X) ∧
        ((m : ℕ∞) ≤ fw X → tcpWidth (T₁.comp T₂) = fw X)) :
    (∀ k : ℕ, m ≤ k → ∃ T₁ T₂ : DOCTriple (2 * m * k), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
        IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
        IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
        IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
        fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧ tcpWidth (T₁.comp T₂) = k) ∧
      ∀ d : ℕ, ∃ w : ℕ, IsGreatest (compWidths d) (w : ℕ∞) ∧ w ≤ d ∧
        (2 * m ^ 2 ≤ d → d / (2 * m) ≤ w) := by
  have h1 : ∀ k : ℕ, m ≤ k → ∃ T₁ T₂ : DOCTriple (2 * m * k), T₁.IsRealDOC ∧ T₂.IsRealDOC ∧
        IsChannel (docMap T₁) ∧ IsChannel (docMap T₂) ∧
        IsStrictPPT (docMap T₁) ∧ IsStrictPPT (docMap T₂) ∧
        IsEntanglementBreaking (docMap T₁ ∘ docMap T₂) ∧
        fw (T₁.comp T₂).B ≤ m ∧ fw (T₁.comp T₂).C ≤ m ∧ tcpWidth (T₁.comp T₂) = k := by
    intro k hk
    obtain ⟨T₁, T₂, a1, a2, a3, a4, a5, a6, a7, -, -, -, -, a8, a9, -, -, a10⟩ :=
      henc k (by omega) _ (allOnes_posSemidef k)
    rw [fw_allOnes] at a10
    exact ⟨T₁, T₂, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 (by exact_mod_cast hk)⟩
  refine ⟨h1, fun d => ?_⟩
  obtain ⟨w, hw, hwd⟩ := exists_isGreatest_compWidths d
  refine ⟨w, hw, hwd, fun hd => ?_⟩
  have hk : m ≤ d / (2 * m) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc m * (2 * m) = 2 * m ^ 2 := by ring
      _ ≤ d := hd
  obtain ⟨T₁, T₂, a1, a2, -, -, a5, a6, a7, -, -, a10⟩ := h1 _ hk
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (Nat.mul_div_le d (2 * m))
  have hmem : tcpWidth ((padTriple e T₁).comp (padTriple e T₂)) ∈
      compWidths (2 * m * (d / (2 * m)) + e) :=
    ⟨_, _, padTriple_isRealDOC a1, padTriple_isRealDOC a2,
      padTriple_isPPT a1 ⟨a5.1.posSemidef, a5.2.posSemidef⟩,
      padTriple_isPPT a2 ⟨a6.1.posSemidef, a6.2.posSemidef⟩,
      padTriple_comp_isEntanglementBreaking a1 a2 a7, rfl⟩
  have h2 : ∀ D, D = 2 * m * (d / (2 * m)) + e → IsGreatest (compWidths D) (w : ℕ∞) →
      tcpWidth ((padTriple e T₁).comp (padTriple e T₂)) ≤ w := by
    rintro _ rfl h
    exact h.2 hmem
  replace h2 := h2 d he hw
  rw [padTriple_comp] at h2
  have h3 : ((d / (2 * m) : ℕ) : ℕ∞) ≤ w := a10 ▸ (tcpWidth_le_padTriple _).trans h2
  exact_mod_cast h3

end Growth
end FactorWidthTwoPptChannelCompositions
