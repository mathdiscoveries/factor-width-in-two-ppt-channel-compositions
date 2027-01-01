/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Gram
public import FactorWidthTwoPptChannelCompositions.Gap.Lists

/-! # The YES direction

Lemma 4.1(a)(c) of the written proof (a satisfying assignment gives signs `σ ∈ {±1}^I` with
`C σ = 0`) and Lemma 4.2 (then `Y_φ ∈ FW_k`, `k = 12 M + 1`), through the decomposition
`Y_φ = ½ (F(1, σ) F(1, σ)ᵀ + F(1, -σ) F(1, -σ)ᵀ) + (12 M - h) ∑_i R e_i (R e_i)ᵀ +
½ ∑_{i, j} R (σ_i e_i - σ_j e_j) (R (σ_i e_i - σ_j e_j))ᵀ`, `h = |I|`. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap

open Finset Matrix

/-! ## Lemma 4.1(a)(c) -/

/-- The sign of a variable in Lemma 4.1(c): `-1` if it is true, `1` if it is false. -/
def sgnOf (b : Bool) : ℤ := if b then -1 else 1

/-- `∑_r ε_{c,r} σ_{j(c,r)} + 1` with `σ_j = sgnOf (τ j)`: the sum of the four signs of the slots of
clause `c` other than the private ones, with `σ_g = 1`. -/
def qVal (L : List (ℕ × Bool)) (τ : ℕ → Bool) (c : ℕ) : ℤ :=
  (∑ r ∈ range 3, slotSgn L (3 * c + r) * sgnOf (τ (slotVar L (3 * c + r)))) + 1

/-- The private sign chosen from `q` as in Lemma 4.1(a): `-1` if `q > 0`, `1` if `q < 0`, and for `q
= 0` it is `1` if `t = 0` and `-1` otherwise. -/
def privSign (q : ℤ) (t : ℕ) : ℤ :=
  if 0 < q then -1 else if q < 0 then 1 else if t = 0 then 1 else -1

/-- The signs `σ` of Lemma 4.1(c): `sgnOf (τ j)` at the variable `(0, j)`, `privSign (qVal L τ (p /
2)) (p % 2)` at the private index `(2, p)`, and `1` at every other pair (in particular at `g` and at
the dummies). -/
def yesSign (L : List (ℕ × Bool)) (τ : ℕ → Bool) (i : ℕ × ℕ) : ℤ :=
  if i.1 = 0 then sgnOf (τ i.2)
  else if i.1 = 2 then privSign (qVal L τ (i.2 / 2)) (i.2 % 2) else 1

/-- Needed for Lemma 4.2. -/
theorem yesSign_cases (L : List (ℕ × Bool)) (τ : ℕ → Bool) (i : ℕ × ℕ) :
    yesSign L τ i = 1 ∨ yesSign L τ i = -1 := by
  unfold yesSign sgnOf privSign; split_ifs <;> simp

/-- Lemma 4.1(c) of the written proof, clause by clause. -/
theorem yesSign_clause (L : List (ℕ × Bool)) (τ : ℕ → Bool) (c : ℕ) (hc : litSat L τ c = true) :
    (∑ r ∈ range 3, slotSgn L (3 * c + r) * yesSign L τ (0, slotVar L (3 * c + r))) +
      yesSign L τ (1, 0) + yesSign L τ (2, 2 * c) + yesSign L τ (2, 2 * c + 1) = 0 := by
  have t : ∀ r, slotSgn L (3 * c + r) * sgnOf (τ (slotVar L (3 * c + r))) = 1 ∨
      slotSgn L (3 * c + r) * sgnOf (τ (slotVar L (3 * c + r))) = -1 := fun r => by
    unfold slotSgn sgnOf; split_ifs <;> simp
  obtain ⟨r, hr, hτ⟩ := (litSat_iff L τ c).mp hc
  have tr : slotSgn L (3 * c + r) * sgnOf (τ (slotVar L (3 * c + r))) = -1 := by
    unfold slotSgn sgnOf; rw [hτ]; split_ifs <;> simp_all
  have hq : qVal L τ c = 2 ∨ qVal L τ c = 0 ∨ qVal L τ c = -2 := by
    unfold qVal
    simp only [sum_range_succ, sum_range_zero, zero_add] at tr ⊢
    have t0 := t 0; have t1 := t 1; have t2 := t 2
    interval_cases r <;> omega
  have e1 : (2 * c) / 2 = c := by omega
  have e2 : (2 * c + 1) / 2 = c := by omega
  simp only [yesSign, e1, e2]
  simp only [show ((1 : ℕ) = 0) ↔ False by decide, show ((2 : ℕ) = 0) ↔ False by decide,
    show ((1 : ℕ) = 2) ↔ False by decide, ite_false, ite_true, Nat.mul_mod_right,
    Nat.mul_add_mod_self_left]
  have : (∑ r ∈ range 3, slotSgn L (3 * c + r) * sgnOf (τ (slotVar L (3 * c + r)))) =
      qVal L τ c - 1 := by unfold qVal; ring
  rw [this]
  rcases hq with h | h | h <;> rw [h] <;> simp [privSign]

/-! ## The decomposition of Lemma 4.2 -/

/-- Proof of Lemma 4.2, the decomposition of `L I - σ σᵀ`. -/
theorem double_sum_eq {α : Type*} (S : Finset α) (σ a b : α → ℝ) (hσ : ∀ i, σ i * σ i = 1) :
    ∑ i ∈ S, ∑ j ∈ S, (σ i * a i - σ j * a j) * (σ i * b i - σ j * b j) =
      2 * S.card * ∑ i ∈ S, a i * b i -
        2 * ((∑ i ∈ S, σ i * a i) * (∑ i ∈ S, σ i * b i)) := by
  have e : ∀ i j, (σ i * a i - σ j * a j) * (σ i * b i - σ j * b j) =
      a i * b i + a j * b j - (σ i * a i) * (σ j * b j) - (σ j * a j) * (σ i * b i) := by
    intro i j; linear_combination (a i * b i) * hσ i + (a j * b j) * hσ j
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum,
    ← sum_mul]
  ring

variable (L : List (ℕ × Bool))

/-- `F(1, ε σ) = f + ε R σ` on `Fin N`. -/
def yesVec (σ : ℕ × ℕ → ℝ) (ε : ℝ) : Fin (25 * (L.length / 3) + 1) → ℝ :=
  fun x => fR L x + ε * ∑ i ∈ idxSet L (L.length / 3), colR L i x * σ i

/-- `R (σ_i e_i - σ_j e_j)` on `Fin N`. -/
def diffVec (σ : ℕ × ℕ → ℝ) (i j : ℕ × ℕ) : Fin (25 * (L.length / 3) + 1) → ℝ :=
  fun x => σ i * colR L i x - σ j * colR L j x

/-- Proof of Lemma 4.2, the decomposition of `Y_φ`. -/
theorem yMat_decomp (σ : ℕ × ℕ → ℝ) (hσ : ∀ i, σ i * σ i = 1) :
    (yMat L).map ((↑) : ℚ → ℝ) =
      (1 / 2 : ℝ) • (vecMulVec (yesVec L σ 1) (yesVec L σ 1) +
        vecMulVec (yesVec L σ (-1)) (yesVec L σ (-1))) +
      ((12 * (L.length / 3 : ℕ) : ℝ) - (idxSet L (L.length / 3)).card) •
        ∑ i ∈ idxSet L (L.length / 3), vecMulVec (colR L i) (colR L i) +
      (1 / 2 : ℝ) • ∑ i ∈ idxSet L (L.length / 3), ∑ j ∈ idxSet L (L.length / 3),
        vecMulVec (diffVec L σ i j) (diffVec L σ i j) := by
  rw [yMat_real_eq]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
    smul_eq_mul, yesVec, diffVec]
  have hd := double_sum_eq (idxSet L (L.length / 3)) σ (fun i => colR L i x)
    (fun i => colR L i y) hσ
  rw [hd]
  have h1 : ∑ i ∈ idxSet L (L.length / 3), colR L i x * σ i =
      ∑ i ∈ idxSet L (L.length / 3), σ i * colR L i x :=
    sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∑ i ∈ idxSet L (L.length / 3), colR L i y * σ i =
      ∑ i ∈ idxSet L (L.length / 3), σ i * colR L i y :=
    sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, h2]
  ring

/-! ## Supports -/

/-- Needed for the support counts in the proof of Lemma 4.2. -/
theorem card_filter_le_of_subset {N : ℕ} (v : Fin N → ℝ) (Ω : Finset ℕ)
    (h : ∀ x : Fin N, v x ≠ 0 → (x : ℕ) ∈ Ω) : (univ.filter fun x => v x ≠ 0).card ≤ Ω.card :=
  card_le_card_of_injOn (fun x => (x : ℕ)) (fun x hx => h x (mem_filter.mp hx).2)
    (Fin.val_injective.injOn)

/-- Proof of Lemma 4.2, the count `2 (d_i + d_j) + M` (here with `9 M + 4`). -/
theorem card_supp_le (M : ℕ) (i j : ℕ × ℕ) :
    (Icc 1 (8 * M) ∪ Icc (24 * M + 1) (25 * M) ∪ extraCoords M i ∪ extraCoords M j).card ≤
      9 * M + 4 := by
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (card_union_le _ _) _) _).trans ?_
  have := card_extraCoords_le M i
  have := card_extraCoords_le M j
  simp only [Nat.card_Icc]
  omega

/-- Proof of Lemma 4.2, the support of `R e_i`. -/
theorem colR_support (i : ℕ × ℕ) (hM : 1 ≤ L.length / 3) :
    (univ.filter fun x => colR L i x ≠ 0).card ≤ 12 * (L.length / 3) + 1 := by
  refine (card_filter_le_of_subset _ _ fun x hx => ?_).trans
    ((card_supp_le (L.length / 3) i i).trans (by omega))
  have := rowVal_support L (L.length / 3) x x.isLt i (by
    intro h0; apply hx; simp [colR, h0])
  simp only [mem_union] at this ⊢
  tauto

/-- Proof of Lemma 4.2, the support of `R (σ_i e_i - σ_j e_j)`. -/
theorem diffVec_support (σ : ℕ × ℕ → ℝ) (i j : ℕ × ℕ) (hM : 1 ≤ L.length / 3) :
    (univ.filter fun x => diffVec L σ i j x ≠ 0).card ≤ 12 * (L.length / 3) + 1 := by
  refine (card_filter_le_of_subset _ _ fun x hx => ?_).trans
    ((card_supp_le (L.length / 3) i j).trans (by omega))
  by_cases hi : rowVal L (L.length / 3) x i = 0
  · have hj : rowVal L (L.length / 3) x j ≠ 0 := by
      intro hj; apply hx; simp [diffVec, colR, hi, hj]
    have := rowVal_support L (L.length / 3) x x.isLt j hj
    simp only [mem_union] at this ⊢
    tauto
  · have := rowVal_support L (L.length / 3) x x.isLt i hi
    simp only [mem_union] at this ⊢
    tauto

/-- Proof of Lemma 4.2, the support of `F(1, ±σ)`. -/
theorem yesVec_support (σ : ℕ × ℕ → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hC : ∀ c < L.length / 3,
      (∑ r ∈ range 3, (slotSgn L (3 * c + r) : ℝ) * σ (0, slotVar L (3 * c + r))) +
        σ (1, 0) + σ (2, 2 * c) + σ (2, 2 * c + 1) = 0)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (univ.filter fun x => yesVec L σ ε x ≠ 0).card ≤ 12 * (L.length / 3) + 1 := by
  set M := L.length / 3 with hM
  let g : ℕ → ℝ := fun x => (fVal M x : ℝ) +
    ε * ∑ i ∈ idxSet L M, (rowVal L M x i : ℝ) * σ i
  have hg : ∀ x : Fin (25 * M + 1), yesVec L σ ε x = g x := fun x => by
    simp [yesVec, g, fR, colR, hM]
  simp only [hg]
  rw [card_fin_filter (25 * M + 1) (fun x => g x ≠ 0)]
  rw [show 25 * M + 1 = 2 * (12 * M) + 1 + M by ring, sum_range_pairs]
  have h0 : (if g 0 ≠ 0 then 1 else 0) ≤ 1 := by split_ifs <;> simp
  have hp : ∀ j ∈ range (12 * M), pairSum (fun x => if g x ≠ 0 then 1 else 0) j ≤ 1 := by
    intro j hj
    have hj' := mem_range.mp hj
    obtain ⟨k0, k5, k2, p2, s1, s2⟩ := pair_coords L M j hj'
    have e1 := sum_rowVal_pair L M (2 * j + 1) (by omega) k0 k5 (β := ℝ) σ
    have e2 := sum_rowVal_pair L M (2 * j + 2) (by omega) (by rw [k2]; exact k0)
      (by rw [k2]; exact k5) (β := ℝ) σ
    rw [p2, s2] at e2
    rw [s1] at e1
    have f1 : fVal M (2 * j + 1) = 1 := by simp [fVal]; omega
    have f2 : fVal M (2 * j + 2) = 1 := by simp [fVal]; omega
    simp only [pairSum, g, e1, e2, f1, f2]
    rcases hσ (pairIdx L M (2 * j + 1)) with h | h <;> rcases hε with h' | h' <;>
      simp [h, h']
  have hc : ∀ c ∈ range M, (if g (2 * (12 * M) + 1 + c) ≠ 0 then 1 else 0) = 0 := by
    intro c hc
    have hc' := mem_range.mp hc
    obtain ⟨k5, ki⟩ := clause_coord M c
    have e := sum_rowVal_clause L M (24 * M + 1 + c) (by omega) k5 (β := ℝ) σ
    rw [ki] at e
    have f : fVal M (24 * M + 1 + c) = 0 := by unfold fVal; rw [ite_eq_right (by omega)]
    rw [show 2 * (12 * M) + 1 + c = 24 * M + 1 + c by ring]
    simp [g, e, f, hC c hc']
  calc _ ≤ 1 + ∑ j ∈ range (12 * M), 1 + ∑ c ∈ range M, 0 := by
        gcongr with j hj c' hc''
        · exact hp j hj
        · exact (hc c' hc'').le
    _ = 12 * M + 1 := by simp; ring

/-! ## Lemma 4.2 -/

/-- Lemmas 4.1(c) and 4.2 of the written proof. -/
theorem yMat_yes' (h : LitSatisfiable L) :
    (yMat L).map ((↑) : ℚ → ℝ) ∈ FW (25 * (L.length / 3) + 1) (12 * (L.length / 3) + 1) := by
  rw [FW_eq_GFW]
  rcases Nat.eq_zero_or_pos (L.length / 3) with hM0 | hM
  · refine GFW_mono ?_ (GFW_of_posSemidef (yMat_posSemidef' L))
    simp [hM0]
  obtain ⟨τ, hτ⟩ := h
  set σ : ℕ × ℕ → ℝ := fun i => (yesSign L τ i : ℝ) with hσdef
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    rcases yesSign_cases L τ i with h | h <;> simp [σ, h]
  have hσ2 : ∀ i, σ i * σ i = 1 := fun i => by
    rcases hσ i with h | h <;> rw [h] <;> norm_num
  have hC : ∀ c < L.length / 3,
      (∑ r ∈ range 3, (slotSgn L (3 * c + r) : ℝ) * σ (0, slotVar L (3 * c + r))) +
        σ (1, 0) + σ (2, 2 * c) + σ (2, 2 * c + 1) = 0 := fun c hc => by
    have := yesSign_clause L τ c (hτ c hc)
    simp only [σ]
    exact_mod_cast this
  rw [yMat_decomp L σ hσ2]
  have hcard := card_idxSet_le L (L.length / 3)
  refine GFW_add_mem (GFW_add_mem ?_ ?_) ?_
  · refine GFW_smul_mem (GFW_add_mem ?_ ?_) (by norm_num)
    · exact GFW_vecMulVec _ (yesVec_support L σ hσ hC 1 (Or.inl rfl))
    · exact GFW_vecMulVec _ (yesVec_support L σ hσ hC (-1) (Or.inr rfl))
  · refine GFW_smul_mem (GFW_sum_mem _ _ fun i _ => GFW_vecMulVec _ (colR_support L i hM)) ?_
    have : ((idxSet L (L.length / 3)).card : ℝ) ≤ 12 * (L.length / 3 : ℕ) := by
      exact_mod_cast (by omega : (idxSet L (L.length / 3)).card ≤ 12 * (L.length / 3))
    linarith
  · refine GFW_smul_mem (GFW_sum_mem _ _ fun i _ => GFW_sum_mem _ _ fun j _ =>
      GFW_vecMulVec _ (diffVec_support L σ i j hM)) (by norm_num)

end FactorWidthTwoPptChannelCompositions.Gap
