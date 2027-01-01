/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Defs
public import FactorWidthTwoPptChannelCompositions.Gap.Sums

/-! # Literal lists of formulas and of copies

The literal list of an `E3CNF` formula and the copies `φ^(r)` of Theorem B: lengths, the entries
of the lists, satisfying assignments, and the counts of clauses that an assignment makes true
(Section 4.1 and the end of the proof of Theorem B in the written proof). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap

open Finset

/-- Needed for the entries of `litList` and `litCopies`. -/
theorem getD_flatMap_const {α β : Type*} (l : List α) (g : α → List β) (m : ℕ)
    (hg : ∀ a, (g a).length = m) (c s : ℕ) (hc : c < l.length) (hs : s < m) (d : β) :
    (l.flatMap g).getD (m * c + s) d = (g l[c]).getD s d := by
  induction l generalizing c with
  | nil => simp at hc
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases c with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rw [hg a]; exact hs)
    | succ c =>
      rw [List.getD_append_right _ _ _ _ (by rw [hg a, Nat.mul_succ]; omega)]
      have : m * (c + 1) + s - (g a).length = m * c + s := by rw [hg a, Nat.mul_succ]; omega
      rw [this, ih c (by simp at hc; omega)]
      simp

/-- Needed for the lengths of `litList` and `litCopies`. -/
theorem length_flatMap_const {α β : Type*} (l : List α) (g : α → List β) (m : ℕ)
    (hg : ∀ a, (g a).length = m) : (l.flatMap g).length = m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hg a]; simp; ring

/-- Needed to count the satisfied clauses in `LitNo`. -/
theorem length_filter_range (n : ℕ) (q : ℕ → Bool) :
    ((List.range n).filter q).length = ∑ c ∈ range n, if q c = true then 1 else 0 := by
  rw [← Finset.card_filter]
  rfl

/-- Needed for the NO case of Section 4.1 of the written proof. -/
theorem length_filter_range_eq_countP {α : Type*} (l : List α) (p : α → Bool) (q : ℕ → Bool)
    (h : ∀ c (hc : c < l.length), q c = p l[c]) :
    ((List.range l.length).filter q).length = l.countP p := by
  induction l generalizing q with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map,
      List.countP_cons]
    have h0 : q 0 = p a := h 0 (by simp)
    have := ih (q ∘ Nat.succ) (fun c hc => by
      have e := h (c + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at e
      exact e)
    rw [h0]
    cases p a <;> simp [this]

/-- Needed for Lemma 4.1 and for the copies of Theorem B. -/
theorem litSat_iff (L : List (ℕ × Bool)) (σ : ℕ → Bool) (c : ℕ) :
    litSat L σ c = true ↔ ∃ r < 3, σ (slotVar L (3 * c + r)) =
      (L.getD (3 * c + r) (0, true)).2 := by
  simp [litSat, List.any_eq_true, slotVar]

/-- Needed for the copies of Theorem B. -/
theorem litSat_congr (L : List (ℕ × Bool)) (σ τ : ℕ → Bool) (c : ℕ)
    (h : ∀ r < 3, σ (slotVar L (3 * c + r)) = τ (slotVar L (3 * c + r))) :
    litSat L σ c = litSat L τ c := by
  rw [Bool.eq_iff_iff, litSat_iff, litSat_iff]
  constructor
  · rintro ⟨r, hr, h'⟩; exact ⟨r, hr, by rw [← h r hr]; exact h'⟩
  · rintro ⟨r, hr, h'⟩; exact ⟨r, hr, by rw [h r hr]; exact h'⟩

/-- The three literals of a clause as pairs (variable, sign). -/
def clauseLits {n : ℕ} (c : Fin 3 → Fin n × Bool) : List (ℕ × Bool) :=
  [((c 0).1.val, (c 0).2), ((c 1).1.val, (c 1).2), ((c 2).1.val, (c 2).2)]

/-- Needed for the entries of `litList`. -/
theorem litList_eq (φ : E3CNF) : litList φ = φ.clauses.flatMap clauseLits := rfl

/-- Section 4.1 of the written proof. -/
theorem length_litList' (φ : E3CNF) : (litList φ).length = 3 * φ.clauses.length :=
  length_flatMap_const _ _ 3 (fun _ => rfl)

/-- Needed for the clauses of `litList` (Section 4.1 of the written proof). -/
theorem litList_getD (φ : E3CNF) (c : ℕ) (hc : c < φ.clauses.length) (r : Fin 3)
    (d : ℕ × Bool) :
    (litList φ).getD (3 * c + r) d = ((φ.clauses[c] r).1.val, (φ.clauses[c] r).2) := by
  rw [litList_eq, getD_flatMap_const _ _ 3 (fun _ => rfl) c r hc r.isLt]
  fin_cases r <;> rfl

/-- Section 4.1 of the written proof, the clauses of the literal list. -/
theorem litSat_litList (φ : E3CNF) (σ : ℕ → Bool) (c : ℕ) (hc : c < φ.clauses.length) :
    litSat (litList φ) σ c = true ↔ ∃ r : Fin 3, σ (φ.clauses[c] r).1.val =
      (φ.clauses[c] r).2 := by
  rw [litSat_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨⟨r, hr⟩, ?_⟩
    have e := litList_getD φ c hc ⟨r, hr⟩ (0, true)
    simp only [slotVar] at h
    simp only [e] at h
    exact h
  · rintro ⟨r, h⟩
    refine ⟨r, r.isLt, ?_⟩
    have e := litList_getD φ c hc r (0, true)
    simp only [slotVar, e]
    exact h

/-- Section 4.1 of the written proof, YES case. -/
theorem litSatisfiable_of_satisfiable' (φ : E3CNF) (h : φ.Satisfiable) :
    LitSatisfiable (litList φ) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun j => if hj : j < φ.vars then σ ⟨j, hj⟩ else false, fun c hc => ?_⟩
  rw [length_litList', Nat.mul_div_cancel_left _ (by norm_num)] at hc
  rw [litSat_litList φ _ c hc]
  obtain ⟨r, hr⟩ := hσ _ (List.getElem_mem hc)
  exact ⟨r, by simp [hr]⟩

/-- Section 4.1 of the written proof, NO case (Håstad's theorem with `ε = 1/16`). -/
theorem litNo_of_no' (φ : E3CNF) (h1 : φ.clauses ≠ [])
    (h2 : ∀ σ, (φ.numSat σ : ℝ) ≤ (7 / 8 + 1 / 16) * φ.clauses.length) :
    LitNo (litList φ) := by
  rw [LitNo, length_litList', Nat.mul_div_cancel_left _ (by norm_num)]
  refine ⟨List.length_pos_iff.mpr h1, fun τ => ?_⟩
  have hc := h2 (fun i => τ i.val)
  have e : ((List.range φ.clauses.length).filter fun c => litSat (litList φ) τ c).length =
      φ.numSat (fun i => τ i.val) := by
    rw [E3CNF.numSat]
    refine length_filter_range_eq_countP _ _ _ (fun c hc => ?_)
    rw [Bool.eq_iff_iff, litSat_litList φ τ c hc]
    simp
  rw [e]
  have : (16 * φ.numSat (fun i => τ i.val) : ℝ) ≤ 15 * φ.clauses.length := by linarith
  exact_mod_cast this

/-- The literals of `L` with every variable shifted by `t V`. -/
def copyBlock (L : List (ℕ × Bool)) (V t : ℕ) : List (ℕ × Bool) :=
  L.map fun l => (l.1 + t * V, l.2)

/-- Needed for the entries of `litCopies`. -/
theorem litCopies_eq (L : List (ℕ × Bool)) (V r : ℕ) :
    litCopies L V r = (List.range r).flatMap (copyBlock L V) := rfl

/-- Proof of Theorem B, the copies `φ^(r)`. -/
theorem length_litCopies' (L : List (ℕ × Bool)) (V r : ℕ) :
    (litCopies L V r).length = r * L.length := by
  rw [litCopies_eq, length_flatMap_const _ _ L.length (fun _ => by simp [copyBlock])]
  simp [Nat.mul_comm]

/-- Needed for the clauses of the copies (proof of Theorem B). -/
theorem litCopies_getD (L : List (ℕ × Bool)) (V r t s : ℕ) (ht : t < r) (hs : s < L.length)
    (d : ℕ × Bool) :
    (litCopies L V r).getD (L.length * t + s) d = (L[s].1 + t * V, L[s].2) := by
  rw [litCopies_eq, getD_flatMap_const _ _ L.length (fun _ => by simp [copyBlock]) t s
    (by simpa using ht) hs]
  simp [copyBlock, List.getD_eq_getElem?_getD, hs]

/-- Proof of Theorem B, the number of clauses of `φ^(r)`. -/
theorem length_litCopies_div (L : List (ℕ × Bool)) (V r : ℕ) (h3 : L.length % 3 = 0) :
    (litCopies L V r).length / 3 = L.length / 3 * r := by
  rw [length_litCopies']
  obtain ⟨M, hM⟩ := Nat.dvd_of_mod_eq_zero h3
  rw [hM, show r * (3 * M) = 3 * (M * r) by ring, Nat.mul_div_cancel_left _ (by norm_num),
    Nat.mul_div_cancel_left _ (by norm_num)]

/-- Proof of Theorem B, the copies on disjoint sets of variables. -/
theorem litSat_litCopies (L : List (ℕ × Bool)) (V r : ℕ) (h3 : L.length % 3 = 0) (σ : ℕ → Bool)
    (t c : ℕ) (ht : t < r) (hc : c < L.length / 3) :
    litSat (litCopies L V r) σ (L.length / 3 * t + c) =
      litSat L (fun j => σ (j + t * V)) c := by
  rw [Bool.eq_iff_iff, litSat_iff, litSat_iff]
  have key : ∀ q < 3, (litCopies L V r).getD (3 * (L.length / 3 * t + c) + q) (0, true) =
      ((L.getD (3 * c + q) (0, true)).1 + t * V, (L.getD (3 * c + q) (0, true)).2) := by
    intro q hq
    have hs : 3 * c + q < L.length := by omega
    have e : 3 * (L.length / 3 * t + c) + q = L.length * t + (3 * c + q) := by
      have : L.length = 3 * (L.length / 3) := by omega
      conv_rhs => rw [this]
      ring
    rw [e, litCopies_getD L V r t _ ht hs]
    simp [List.getD_eq_getElem?_getD, hs]
  constructor
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, ?_⟩
    simp only [slotVar] at h ⊢
    rw [key q hq] at h
    exact h
  · rintro ⟨q, hq, h⟩
    refine ⟨q, hq, ?_⟩
    simp only [slotVar] at h ⊢
    rw [key q hq]
    exact h

/-- Proof of Theorem B, satisfiable case. -/
theorem litSatisfiable_copies' (L : List (ℕ × Bool)) (V r : ℕ) (h3 : L.length % 3 = 0)
    (hV : ∀ l ∈ L, l.1 < V) (h : LitSatisfiable L) : LitSatisfiable (litCopies L V r) := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun j => σ (j % V), fun c' hc' => ?_⟩
  rw [length_litCopies_div L V r h3] at hc'
  set M := L.length / 3 with hM
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · simp [h0] at hc'
    · exact h0
  have e : c' = M * (c' / M) + c' % M := (Nat.div_add_mod c' M).symm
  have ht : c' / M < r := by
    rw [Nat.div_lt_iff_lt_mul hMpos]; rw [Nat.mul_comm]; exact hc'
  rw [e, litSat_litCopies L V r h3 _ _ _ ht (Nat.mod_lt _ hMpos)]
  rw [litSat_congr L _ σ]
  · exact hσ _ (Nat.mod_lt _ hMpos)
  · intro q hq
    have hs : 3 * (c' % M) + q < L.length := by
      have := Nat.mod_lt c' hMpos; omega
    have hv : slotVar L (3 * (c' % M) + q) < V := by
      simp only [slotVar, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
        Option.getD_some]
      exact hV _ (List.getElem_mem hs)
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- Proof of Theorem B, NO case. -/
theorem litNo_copies' (L : List (ℕ × Bool)) (V r : ℕ) (h3 : L.length % 3 = 0)
    (hr : 1 ≤ r) (h : LitNo L) : LitNo (litCopies L V r) := by
  obtain ⟨hM, hno⟩ := h
  have eM := length_litCopies_div L V r h3
  refine ⟨by rw [eM]; exact Nat.one_le_iff_ne_zero.mpr (by positivity), fun τ => ?_⟩
  rw [eM, length_filter_range, sum_range_mul_split]
  have hb : ∀ t ∈ range r, 16 * (∑ c ∈ range (L.length / 3),
      if litSat (litCopies L V r) τ (L.length / 3 * t + c) = true then 1 else 0) ≤
      15 * (L.length / 3) := by
    intro t ht
    have := hno (fun j => τ (j + t * V))
    rw [length_filter_range] at this
    refine le_of_eq_of_le ?_ this
    congr 1
    refine sum_congr rfl fun c hc => ?_
    rw [litSat_litCopies L V r h3 τ t c (mem_range.mp ht) (mem_range.mp hc)]
  calc 16 * ∑ t ∈ range r, ∑ c ∈ range (L.length / 3),
        (if litSat (litCopies L V r) τ (L.length / 3 * t + c) = true then 1 else 0)
      = ∑ t ∈ range r, 16 * ∑ c ∈ range (L.length / 3),
        (if litSat (litCopies L V r) τ (L.length / 3 * t + c) = true then 1 else 0) := by
        rw [mul_sum]
    _ ≤ ∑ _t ∈ range r, 15 * (L.length / 3) := sum_le_sum hb
    _ = 15 * (L.length / 3 * r) := by rw [sum_const, card_range, smul_eq_mul]; ring

end FactorWidthTwoPptChannelCompositions.Gap
