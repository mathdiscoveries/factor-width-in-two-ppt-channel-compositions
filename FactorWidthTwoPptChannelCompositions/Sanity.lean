/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Main
public import FactorWidthTwoPptChannelCompositions.Tree
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Positivity

/-! # Sanity checks

1. For every compared theorem, a witness that its binders and hypotheses can be satisfied
   together. The cited hypothesis `HastadE3SAT` is left out of the witnesses.
   The promise of the TCP-width problem holds for an input built from the identity channel on
   `1 × 1` matrices, for every `m ≥ 1`.
2. For every definition used in the statements, a test that holds and a test that fails. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Sanity
open FactorWidthTwoPptChannelCompositions Matrix Function
open scoped ENNReal ComplexOrder

/-! ## Test objects -/

/-- The triple `(1, 1, 1)` of order `1`: its DOC map is the identity on `1 × 1` matrices. -/
def idTriple : DOCTriple 1 := DOCTriple.mk 1 1 1

/-- The triple `(-1, 0, 0)` of order `1`, with a negative population entry. -/
def negTriple : DOCTriple 1 := DOCTriple.mk (-1) 0 0

/-- The input of the TCP-width problem made of two copies of `idTriple` and the bound `k`. -/
def idPair (k : ℕ) : DOCPairInstance := DOCPairInstance.mk 1 1 1 1 1 1 1 k

private theorem fin1_eq (i : Fin 1) : i = 0 := Subsingleton.elim _ _

private theorem docMap_id (Y : Matrix (Fin 1) (Fin 1) ℂ) : docMap idTriple Y = Y := by
  ext i j
  rw [fin1_eq i, fin1_eq j]
  simp [docMap, idTriple]

private theorem choi_id : choi (fun Y : Matrix (Fin 1) (Fin 1) ℂ => Y) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [fin1_eq i, fin1_eq j, fin1_eq k, fin1_eq l]
  simp [choi]

private theorem choi_docMap_id : choi (docMap idTriple) = 1 := by
  rw [show docMap idTriple = fun Y => Y from funext docMap_id, choi_id]

private theorem pt_one : partialTranspose (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [fin1_eq i, fin1_eq j, fin1_eq k, fin1_eq l]
  simp [partialTranspose]

private theorem one_mem_FW : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ FW 1 1 := by
  refine ⟨1, fun _ _ => 1, fun s => ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · ext i j
    rw [fin1_eq i, fin1_eq j]
    simp [vecMulVec]

private theorem sum_FW_zero {n r : ℕ} (v : Fin r → Fin n → ℝ)
    (hv : ∀ s, (Finset.univ.filter fun i => v s i ≠ 0).card ≤ 0) :
    ∑ s, vecMulVec (v s) (v s) = 0 := by
  have h0 : ∀ s, v s = 0 := fun s => by
    funext i
    have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 (hv s)))
    simpa using this (Finset.mem_univ i)
  simp [h0]

private theorem fw_one_le : fw (1 : Matrix (Fin 1) (Fin 1) ℝ) ≤ 1 := by
  unfold fw; exact iInf_le_of_le 1 (iInf_le_of_le one_mem_FW (by simp))

private theorem one_le_fw_one : 1 ≤ fw (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  unfold fw
  refine le_iInf₂ fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨r, v, hv, he⟩ := hk
    rw [sum_FW_zero v hv] at he
    exact absurd he one_ne_zero
  · exact_mod_cast hk0

private theorem idTriple_comp : idTriple.comp idTriple = idTriple := by
  have hA : idTriple.A * idTriple.A = 1 := by simp [idTriple]
  simp only [DOCTriple.comp, hA]
  unfold idTriple
  congr 1 <;> ext i j <;> rw [fin1_eq i, fin1_eq j] <;> simp

private theorem idTriple_inTCP : InTCP 1 idTriple := by
  refine ⟨1, fun _ _ => 1, fun _ _ => 1, fun s => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_⟩
  · exact (Finset.card_filter_le _ _).trans (by simp)
  all_goals rw [fin1_eq i, fin1_eq j]; simp [idTriple]

private theorem not_inTCP_zero_width (T : DOCTriple 1) (h : InTCP 0 T) : T.A = 0 := by
  obtain ⟨r, x, y, hw, hA, -, -⟩ := h
  have hx : ∀ s i, x s i = 0 ∧ y s i = 0 := fun s i => by
    have := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 (hw s)))
    simpa [not_or] using this (Finset.mem_univ i)
  ext i j
  rw [hA]
  simp [hx]

private theorem not_inTCP_neg (k : ℕ) : ¬ InTCP k negTriple := by
  rintro ⟨r, x, y, -, hA, -, -⟩
  have h := hA 0 0
  have : (0 : ℝ) ≤ ∑ s, ‖x s 0‖ ^ 2 * ‖y s 0‖ ^ 2 := by positivity
  simp [negTriple] at h
  linarith

private theorem idTriple_isRealDOC : idTriple.IsRealDOC :=
  ⟨isSymm_one, isSymm_one, fun _ => ⟨rfl, rfl⟩⟩

private theorem idTriple_channel : IsChannel (docMap idTriple) :=
  ⟨choi_docMap_id ▸ PosSemidef.one, fun Y => by rw [docMap_id]⟩

private theorem idTriple_strictPPT : IsStrictPPT (docMap idTriple) := by
  refine ⟨?_, ?_⟩
  · rw [choi_docMap_id]; exact PosDef.one
  · rw [choi_docMap_id, pt_one]; exact PosDef.one

private theorem idTriple_eb : IsEntanglementBreaking (docMap idTriple ∘ docMap idTriple) := by
  refine ⟨1, fun _ _ => 1, fun _ _ => 1, ?_⟩
  have : docMap idTriple ∘ docMap idTriple = fun Y => Y := by
    funext Y; simp [docMap_id]
  rw [this, choi_id]
  ext ⟨i, k⟩ ⟨j, l⟩
  rw [fin1_eq i, fin1_eq j, fin1_eq k, fin1_eq l]
  simp [vecMulVec]

private theorem idPair_first (k : ℕ) : (idPair k).first = idTriple := by
  simp only [idPair, DOCPairInstance.first, idTriple]
  congr 1 <;> ext i j <;> rw [fin1_eq i, fin1_eq j] <;> simp

private theorem idPair_second (k : ℕ) : (idPair k).second = idTriple := by
  simp only [idPair, DOCPairInstance.second, idTriple]
  congr 1 <;> ext i j <;> rw [fin1_eq i, fin1_eq j] <;> simp

private theorem idPair_promise (m k : ℕ) (hm : 1 ≤ m) (hk : m ≤ k) :
    DOCPairInstance.Promise m (idPair k) := by
  have hfw : fw (idTriple.comp idTriple).B ≤ m ∧ fw (idTriple.comp idTriple).C ≤ m := by
    rw [idTriple_comp]
    exact ⟨fw_one_le.trans (by exact_mod_cast hm), fw_one_le.trans (by exact_mod_cast hm)⟩
  unfold DOCPairInstance.Promise
  rw [idPair_first, idPair_second]
  exact ⟨idTriple_isRealDOC, idTriple_isRealDOC, idTriple_channel, idTriple_channel,
    idTriple_strictPPT, idTriple_strictPPT, idTriple_eb, hfw.1, hfw.2, hk⟩

/-! ## Machines -/

private theorem iterate_halt {σ : Type*} (f : σ → Option σ) {a : Option σ} {b c : σ} {m n : ℕ}
    (hb : (flip bind f)^[m] a = some b) (hc : (flip bind f)^[n] a = some c)
    (fb : f b = none) (hmn : m ≤ n) : b = c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmn
  rw [iterate_add_apply, hb] at hc
  cases k with
  | zero => exact Option.some.inj hc
  | succ k =>
    have h1 : flip bind f (some b) = none := fb
    have h2 : ∀ k, (flip bind f)^[k] (none : Option σ) = none := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply]; exact ih
    rw [iterate_succ_apply, h1, h2] at hc
    cases hc

/-- A machine has at most one output on every input. -/
private theorem outputs_unique {tm : Turing.FinTM2} {l : List (tm.Γ tm.k₀)}
    {r s : List (tm.Γ tm.k₁)}
    (hr : Turing.TM2Outputs tm l (some r)) (hs : Turing.TM2Outputs tm l (some s)) : r = s := by
  have h : Turing.haltList tm r = Turing.haltList tm s := by
    rcases le_total hr.steps hs.steps with h | h
    · exact iterate_halt tm.step hr.evals_in_steps hs.evals_in_steps rfl h
    · exact (iterate_halt tm.step hs.evals_in_steps hr.evals_in_steps rfl h).symm
  have h1 := congrArg (fun c : tm.Cfg => c.stk tm.k₁) h
  simpa [Turing.haltList] using h1

/-- Instances with the same bit string have the same answer in an NP problem. -/
theorem InNP.same {α : Type} {enc : α → List Bool} {P : α → Prop} (h : InNP enc P) {a b : α}
    (hab : enc a = enc b) (ha : P a) : P b := by
  obtain ⟨p, V, ⟨m⟩, hV⟩ := h
  obtain ⟨c, hc, h1⟩ := (hV a).1 ha
  refine (hV b).2 ⟨c, hab ▸ hc, ?_⟩
  have ho := (m.outputsFun (a, c)).toTM2Outputs
  have ho' := (m.outputsFun (b, c)).toTM2Outputs
  dsimp only at ho ho'
  rw [hab] at ho
  have e := outputs_unique ho ho'
  have e' := List.map_injective_iff.2 m.outputAlphabet.symm.injective e
  rw [← h1]
  exact (List.cons.inj e').1.symm

/-- The empty problem is in NP. -/
theorem inNP_false {α : Type} (enc : α → List Bool) : InNP enc fun _ => False :=
  ⟨0, fun _ => false, PolyTime.computable (fun _ => [false]) (PolyTime.const' _) fun _ => rfl,
    fun _ => by simp⟩

/-! ## Witnesses for the compared theorems -/

/-- Witness for `docMap_comp`. -/
theorem docMap_comp_nonvacuous : ∃ d : ℕ, ∃ _ : DOCTriple d, ∃ _ : DOCTriple d, True :=
  ⟨1, idTriple, idTriple, trivial⟩

/-- Witness for `encoding`: `n = 1` and the positive semidefinite matrix `1`. -/
theorem encoding_nonvacuous :
    ∃ n : ℕ, ∃ _ : 1 ≤ n, ∃ X : Matrix (Fin n) (Fin n) ℝ, ∃ _ : X.PosSemidef, True :=
  ⟨1, le_rfl, 1, PosSemidef.one, trivial⟩

/-- Witness for `linear_growth`: the matrix `1` of order `1` for the encoding; for every `m` a
number `k ≥ m` and an order `d ≥ 2m²`; and for every order `d` some composition whose width is
counted in `compWidths d`. -/
theorem linear_growth_nonvacuous :
    (∃ n : ℕ, ∃ _ : 1 ≤ n, ∃ X : Matrix (Fin n) (Fin n) ℝ, ∃ _ : X.PosSemidef, True) ∧
      (∀ m : ℕ, (∃ k : ℕ, m ≤ k) ∧ ∃ d : ℕ, 2 * m ^ 2 ≤ d) ∧
      ∀ d : ℕ, (compWidths d).Nonempty :=
  ⟨encoding_nonvacuous, fun m => ⟨⟨m, le_rfl⟩, ⟨2 * m ^ 2, le_rfl⟩⟩, Growth.compWidths_nonempty⟩

/-- Witness for `fw_gap_np_hard`: a language in NP, the empty one. -/
theorem fw_gap_np_hard_nonvacuous :
    ∃ (L : List Bool → Prop) (_ : InNP (fun (x : List Bool) => x) L), True :=
  ⟨fun _ => False, inNP_false _, trivial⟩

/-- Witness for `fw_gap_np_hard_ge`: a bound `kmin` and a language in NP, the empty one. -/
theorem fw_gap_np_hard_ge_nonvacuous :
    ∃ (kmin : ℕ) (L : List Bool → Prop) (_ : InNP (fun (x : List Bool) => x) L), True :=
  ⟨0, fun _ => False, inNP_false _, trivial⟩

/-- For `fw_gap_np_hard`: an input that satisfies the promise. -/
theorem fw_gap_np_hard_promise_witness :
    ∃ I : FWInstance, (I.X.map ((↑) : ℚ → ℝ)).PosSemidef :=
  ⟨FWInstance.mk 1 1 1, by simpa using (PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef)⟩

/-- For `fw_gap_np_hard_ge`: for every `kmin`, an input that satisfies the promise. -/
theorem fw_gap_np_hard_ge_promise_witness (kmin : ℕ) :
    ∃ I : FWInstance, (I.X.map ((↑) : ℚ → ℝ)).PosSemidef ∧ kmin ≤ I.k :=
  ⟨FWInstance.mk 1 1 kmin,
    by simpa using (PosSemidef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef), le_rfl⟩

/-- Witness for `doc_fw_encoding_gap_np_hard`: the matrix `1` of order `1`, and for every
`m ≥ 1` an input of the TCP-width problem that satisfies the promise. -/
theorem doc_fw_encoding_gap_np_hard_nonvacuous :
    (∃ n : ℕ, ∃ _ : 1 ≤ n, ∃ X : Matrix (Fin n) (Fin n) ℝ, ∃ _ : X.PosSemidef, True) ∧
      (∃ I : FWInstance, (I.X.map ((↑) : ℚ → ℝ)).PosSemidef) ∧
      ∀ m : ℕ, 1 ≤ m → ∃ I : DOCPairInstance, DOCPairInstance.Promise m I :=
  ⟨encoding_nonvacuous, fw_gap_np_hard_promise_witness, fun m hm => ⟨idPair m, idPair_promise m m hm le_rfl⟩⟩

/-! ## Factor width -/

theorem FW_pos : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ FW 1 1 := one_mem_FW

theorem FW_neg : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∉ FW 1 0 := by
  rintro ⟨r, v, hv, he⟩
  rw [sum_FW_zero v hv] at he
  exact one_ne_zero he

theorem fw_pos : fw (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := le_antisymm fw_one_le one_le_fw_one

theorem fw_neg : fw (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
  rw [fw_pos]; exact one_ne_zero

/-- The zero matrix has factor width `0`. -/
theorem fw_zero : fw (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 :=
  le_antisymm (by unfold fw; exact iInf_le_of_le 0 (iInf_le_of_le ⟨0, fun _ _ => 0, fun s => s.elim0, by simp⟩ (by simp)))
    bot_le

/-! ## DOC triples and maps -/

theorem DOCTriple_pos : (DOCTriple.mk 1 0 0 : DOCTriple 1).A = 1 := rfl

theorem DOCTriple_neg : (DOCTriple.mk 1 0 0 : DOCTriple 1).B ≠ 1 := zero_ne_one

theorem isRealDOC_pos : (DOCTriple.mk 1 1 1 : DOCTriple 1).IsRealDOC := idTriple_isRealDOC

theorem isRealDOC_neg : ¬ (DOCTriple.mk 1 0 0 : DOCTriple 1).IsRealDOC := by
  rintro ⟨-, -, h⟩
  have := (h 0).1
  simp at this

theorem docMap_pos (Y : Matrix (Fin 1) (Fin 1) ℂ) : docMap (DOCTriple.mk 1 1 1) Y = Y :=
  docMap_id Y

theorem docMap_neg : docMap (DOCTriple.mk 0 0 0 : DOCTriple 1) 1 ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [docMap] at this

/-- The DOC map of `(A, B, C)` on `2 × 2` matrices sends `E_01` to `B_01 E_01 + C_10 E_10`. -/
theorem docMap_single (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    docMap (DOCTriple.mk A B C) (Matrix.single 0 1 1) =
      Matrix.of ![![0, (B 0 1 : ℂ)], ![(C 1 0 : ℂ), 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [docMap, Matrix.single_apply]

theorem comp_pos : (DOCTriple.mk 1 1 1 : DOCTriple 1).comp (DOCTriple.mk 1 1 1) =
    DOCTriple.mk 1 1 1 := idTriple_comp

theorem comp_neg : (DOCTriple.mk 1 1 1 : DOCTriple 1).comp (DOCTriple.mk 0 0 0) ≠
    DOCTriple.mk 1 1 1 := by
  intro h
  have := congrArg DOCTriple.A h
  simp [DOCTriple.comp] at this

/-- For `2 × 2` triples `(A, B, B)` and `(D, E, E)` with `E` symmetric, the off-diagonal entry `(0, 1)`
of both composite coherence matrices is `2 B_01 E_01`. -/
theorem comp_coherence (A B D E : Matrix (Fin 2) (Fin 2) ℝ) (hE : E.IsSymm) :
    ((DOCTriple.mk A B B).comp (DOCTriple.mk D E E)).B 0 1 = 2 * B 0 1 * E 0 1 ∧
      ((DOCTriple.mk A B B).comp (DOCTriple.mk D E E)).C 0 1 = 2 * B 0 1 * E 0 1 := by
  have h1 : E 1 0 = E 0 1 := hE.apply 0 1
  simp only [DOCTriple.comp, of_apply, h1, show ((0 : Fin 2) = 1) = False by decide, ↓reduceIte]
  constructor <;> ring

/-! ## Choi matrices, channels, PPT and entanglement breaking -/

theorem choi_pos : choi (fun Y : Matrix (Fin 1) (Fin 1) ℂ => Y) = 1 := choi_id

theorem choi_neg : choi (fun _ : Matrix (Fin 1) (Fin 1) ℂ => 0) ≠ 1 := by
  intro h
  have := congrFun (congrFun h (0, 0)) (0, 0)
  simp [choi] at this

theorem partialTranspose_pos :
    partialTranspose (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) = 1 := pt_one

theorem partialTranspose_neg :
    partialTranspose (Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ)) ≠
      Matrix.single ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (1 : Fin 2)) (1 : ℂ) := by
  intro h
  have := congrFun (congrFun h (0, 0)) (1, 1)
  simp [partialTranspose, Matrix.single_apply] at this

theorem isPPT_pos : IsPPT (docMap (DOCTriple.mk 1 1 1 : DOCTriple 1)) :=
  ⟨idTriple_strictPPT.1.posSemidef, idTriple_strictPPT.2.posSemidef⟩

theorem isPPT_neg : ¬ IsPPT (fun Y : Matrix (Fin 1) (Fin 1) ℂ => -Y) := by
  rintro ⟨h, -⟩
  have h1 := h.diag_nonneg (i := (0, 0))
  simp only [choi, of_apply, Matrix.neg_apply, Matrix.single_apply_same] at h1
  have h2 := (Complex.le_def.1 h1).1
  norm_num at h2

/-- The zero map is PPT, and by `isStrictPPT_neg` it is not strictly PPT. -/
theorem isPPT_zero : IsPPT (fun _ : Matrix (Fin 1) (Fin 1) ℂ => 0) := by
  have h : choi (fun _ : Matrix (Fin 1) (Fin 1) ℂ => (0 : Matrix (Fin 1) (Fin 1) ℂ)) = 0 := by
    ext p q
    simp [choi]
  refine ⟨h ▸ PosSemidef.zero, ?_⟩
  rw [h]
  exact PosSemidef.zero

theorem isStrictPPT_pos : IsStrictPPT (docMap (DOCTriple.mk 1 1 1 : DOCTriple 1)) :=
  idTriple_strictPPT

theorem isStrictPPT_neg : ¬ IsStrictPPT (fun _ : Matrix (Fin 1) (Fin 1) ℂ => 0) := by
  rintro ⟨h, -⟩
  have := h.diag_pos (i := (0, 0))
  simp [choi] at this

theorem isChannel_pos : IsChannel (docMap (DOCTriple.mk 1 1 1 : DOCTriple 1)) := idTriple_channel

theorem isChannel_neg : ¬ IsChannel (fun _ : Matrix (Fin 1) (Fin 1) ℂ => 0) := by
  rintro ⟨-, h⟩
  have := h 1
  simp at this

theorem isEntanglementBreaking_pos :
    IsEntanglementBreaking (docMap idTriple ∘ docMap idTriple) := idTriple_eb

theorem isEntanglementBreaking_neg :
    ¬ IsEntanglementBreaking (fun Y : Matrix (Fin 1) (Fin 1) ℂ => -Y) := by
  rintro ⟨r, u, v, h⟩
  have h1 := congrFun (congrFun h (0, 0)) (0, 0)
  simp only [choi, of_apply, Matrix.neg_apply, Matrix.single_apply_same, Matrix.sum_apply,
    vecMulVec_apply, Pi.star_apply] at h1
  have h2 : ∀ s, (u s 0 * v s 0) * star (u s 0 * v s 0) = ((Complex.normSq (u s 0 * v s 0) : ℝ) : ℂ) :=
    fun s => Complex.mul_conj _
  simp only [h2] at h1
  have h3 := congrArg Complex.re h1
  simp only [Complex.neg_re, Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h3
  have : (0 : ℝ) ≤ ∑ s, Complex.normSq (u s 0 * v s 0) :=
    Finset.sum_nonneg fun s _ => Complex.normSq_nonneg _
  linarith

/-! ## TCP width -/

theorem inTCP_pos : InTCP 1 (DOCTriple.mk 1 1 1 : DOCTriple 1) := idTriple_inTCP

theorem inTCP_neg : ¬ InTCP 5 (DOCTriple.mk (-1) 0 0 : DOCTriple 1) := not_inTCP_neg 5

/-- The empty decomposition in the definition of TCP width. -/
theorem tcpWidth_empty (d : ℕ) : tcpWidth (DOCTriple.mk 0 0 0 : DOCTriple d) = 0 := by
  have hempty : InTCP 0 (DOCTriple.mk 0 0 0 : DOCTriple d) := by
    refine ⟨0, 0, 0, ?_, ?_, ?_, ?_⟩ <;> simp
  exact le_antisymm ((tcpWidth_le_iff _ 0).mpr hempty) bot_le

theorem tcpWidth_pos : tcpWidth (DOCTriple.mk 1 1 1 : DOCTriple 1) = 1 := by
  unfold tcpWidth
  refine le_antisymm (iInf_le_of_le 1 (iInf_le_of_le idTriple_inTCP (by simp))) (le_iInf₂ fun k hk => ?_)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have := congrFun (congrFun (not_inTCP_zero_width _ hk) 0) 0
    simp at this
  · exact_mod_cast hk0

theorem tcpWidth_neg : tcpWidth (DOCTriple.mk (-1) 0 0 : DOCTriple 1) ≠ 1 := by
  have : tcpWidth (DOCTriple.mk (-1) 0 0 : DOCTriple 1) = ⊤ := by
    unfold tcpWidth
    refine le_antisymm le_top (le_iInf₂ fun k hk => absurd hk (not_inTCP_neg k))
  rw [this]; exact ENat.top_ne_one

/-- The identity channel on `1 × 1` matrices, composed with itself, has TCP width `1`. -/
theorem compWidths_pos : (1 : ℕ∞) ∈ compWidths 1 :=
  ⟨idTriple, idTriple, idTriple_isRealDOC, idTriple_isRealDOC, isPPT_pos, isPPT_pos, idTriple_eb,
    by rw [idTriple_comp]; exact tcpWidth_pos⟩

/-- No composition of order `1` has TCP width `2`. -/
theorem compWidths_neg : (2 : ℕ∞) ∉ compWidths 1 := fun h => by
  have := Growth.le_of_mem_compWidths h
  exact absurd this (by norm_num)

/-! ## Bit strings -/

theorem natCode_pos : natCode 2 = [true, true, false, false, true] := by decide

theorem natCode_neg : natCode 1 ≠ natCode 2 := by decide

theorem ratCode_pos : ratCode 3 = false :: (natCode 3 ++ natCode 1) := rfl

theorem ratCode_neg : ratCode 1 ≠ ratCode 2 := by decide

theorem matCode_pos : matCode (1 : Matrix (Fin 1) (Fin 1) ℚ) = ratCode 1 := rfl

theorem matCode_neg :
    matCode (1 : Matrix (Fin 1) (Fin 1) ℚ) ≠ matCode (0 : Matrix (Fin 1) (Fin 1) ℚ) := by
  decide

theorem FWInstance_pos : (FWInstance.mk 1 1 2).k = 2 := rfl

theorem FWInstance_neg : (FWInstance.mk 1 1 2).k ≠ 3 := by decide

theorem encFW_pos : encFW (FWInstance.mk 0 0 0) = [false, false] := by decide

theorem encFW_neg : encFW (FWInstance.mk 0 0 0) ≠ encFW (FWInstance.mk 0 0 1) := by decide

theorem DOCPairInstance_pos : (DOCPairInstance.mk 1 1 1 1 1 1 1 2).k = 2 := rfl

theorem DOCPairInstance_neg : (DOCPairInstance.mk 1 1 1 1 1 1 1 2).k ≠ 3 := by decide

theorem first_pos : (DOCPairInstance.mk 1 1 1 1 1 1 1 2).first = DOCTriple.mk 1 1 1 :=
  idPair_first 2

theorem first_neg : (DOCPairInstance.mk 1 0 1 1 1 1 1 2).first ≠ DOCTriple.mk 1 1 1 := by
  intro h
  have := congrFun (congrFun (congrArg DOCTriple.A h) 0) 0
  simp [DOCPairInstance.first] at this

theorem second_pos : (DOCPairInstance.mk 1 1 1 1 1 1 1 2).second = DOCTriple.mk 1 1 1 :=
  idPair_second 2

theorem second_neg : (DOCPairInstance.mk 1 1 1 1 0 1 1 2).second ≠ DOCTriple.mk 1 1 1 := by
  intro h
  have := congrFun (congrFun (congrArg DOCTriple.A h) 0) 0
  simp [DOCPairInstance.second] at this

theorem encDOCPair_pos : encDOCPair (DOCPairInstance.mk 0 0 0 0 0 0 0 0) = [false, false] := by
  decide

theorem encDOCPair_neg :
    encDOCPair (DOCPairInstance.mk 0 0 0 0 0 0 0 0) ≠
      encDOCPair (DOCPairInstance.mk 0 0 0 0 0 0 0 1) := by decide

theorem promise_pos : DOCPairInstance.Promise 3 (DOCPairInstance.mk 1 1 1 1 1 1 1 3) :=
  idPair_promise 3 3 (by norm_num) le_rfl

theorem promise_neg : ¬ DOCPairInstance.Promise 3 (DOCPairInstance.mk 1 1 1 1 1 1 1 2) := by
  intro h
  have := h.2.2.2.2.2.2.2.2.2
  simp at this

/-! ## NP-hardness -/

theorem pairCode_pos : pairCode [true, false] [false, true] =
    [true, true, true, false, false, false, true] := rfl

theorem pairCode_neg : pairCode [] [false] ≠ pairCode [false] [] := by decide

theorem inNP_pos : InNP (fun b : Bool => [b]) fun _ => False := inNP_false _

/-- A problem is not in NP if a yes-instance and a no-instance have the same bit string. -/
theorem inNP_neg : ¬ InNP (fun _ : Bool => []) fun b => b = true := fun h =>
  absurd (InNP.same h (a := true) (b := false) rfl rfl) (by decide)

/-- A problem that contains every language in NP is NP-hard, with the trivial promise. -/
theorem promiseNPHard_pos : PromiseNPHard
    (fun a : {L : List Bool → Prop // InNP (fun x => x) L} × List Bool => a.2)
    (fun a => a.1.1 a.2) (fun a => ¬ a.1.1 a.2) fun _ => True := by
  intro L hL
  let m := Turing.idComputableInPolyTime fun x : List Bool => x
  exact ⟨fun x => (⟨L, hL⟩, x), ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩,
    fun _ => ⟨trivial, id, id⟩⟩

/-- A promise that no input satisfies does not give an NP-hard problem. -/
theorem promiseNPHard_neg :
    ¬ PromiseNPHard encFW (fun _ => True) (fun _ => True) fun _ => False := fun h => by
  obtain ⟨f, _, hf⟩ := h (fun _ => False) (inNP_false _)
  exact (hf []).1

/-! ## The cited result -/

theorem E3CNF_pos : (E3CNF.mk 1 []).vars = 1 := rfl

theorem E3CNF_neg : (E3CNF.mk 1 []).vars ≠ 2 := by decide

theorem satisfiable_pos : E3CNF.Satisfiable (E3CNF.mk 1 [fun _ => (0, true)]) :=
  ⟨fun _ => true, by simp⟩

theorem satisfiable_neg :
    ¬ E3CNF.Satisfiable (E3CNF.mk 1 [fun _ => (0, true), fun _ => (0, false)]) := by
  rintro ⟨σ, h⟩
  obtain ⟨r, hr⟩ := h _ (List.mem_cons_self ..)
  obtain ⟨r', hr'⟩ := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp at hr hr'
  rw [hr] at hr'
  exact absurd hr' (by decide)

theorem numSat_pos :
    E3CNF.numSat (E3CNF.mk 1 [fun _ => (0, true), fun _ => (0, false)]) (fun _ => true) = 1 := by
  decide

theorem numSat_neg :
    E3CNF.numSat (E3CNF.mk 1 [fun _ => (0, true), fun _ => (0, false)]) (fun _ => true) ≠ 2 := by
  decide

theorem encE3CNF_pos : encE3CNF (E3CNF.mk 0 []) = [false, false] := by decide

theorem encE3CNF_neg : encE3CNF (E3CNF.mk 0 []) ≠ encE3CNF (E3CNF.mk 1 []) := by decide

/-- Håstad's theorem with `ε = 1/16`, the case used in the proof. -/
theorem hastadE3SAT_pos (h : HastadE3SAT) :
    PromiseNPHard encE3CNF E3CNF.Satisfiable
      (fun φ => φ.clauses ≠ [] ∧ ∀ σ, (φ.numSat σ : ℝ) ≤ 15 / 16 * φ.clauses.length)
      (fun _ => True) := by
  have := h (1 / 16) (by norm_num) (by norm_num)
  norm_num at this
  exact this

/-- The cited statement fails when the second case is replaced by "never". -/
theorem hastadE3SAT_neg :
    ¬ PromiseNPHard encE3CNF E3CNF.Satisfiable (fun _ => False) (fun _ => True) := fun h => by
  obtain ⟨f, _, hf⟩ := h (fun _ => False) (inNP_false _)
  exact (hf []).2.2 id

end FactorWidthTwoPptChannelCompositions.Sanity
end
