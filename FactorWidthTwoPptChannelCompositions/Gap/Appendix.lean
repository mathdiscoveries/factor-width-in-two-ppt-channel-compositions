/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Gap.Yes
public import FactorWidthTwoPptChannelCompositions.Gap.No

/-! # Lemma 4.1 and Appendix B

Lemma 4.1(a) as an equivalence, Lemma 4.1(b) and (c) in the layout of `Rows` (one pair of
coordinates per slot), and Lemmas B.1 and B.2 of Appendix B of the written proof for the matrices
`P` and `T = 81 P - e_0 e_0ᵀ` of `No`. In this layout an index `i` of `I` has one pair of
coordinates for each slot it occupies (a variable), `M` pairs (`g`) or one pair (a private index or
a dummy), so the weight `d_i` of the written proof is the number of pairs `j < 12 M` with
`pairIdx L M (2 j + 1) = i`; the sums over `i` weighted by `d_i` are written as sums over the
pairs. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.Gap

open Finset Matrix

/-! ## Lemma 4.1 -/

/-- Lemma 4.1(a) of the written proof. -/
theorem lemma41a (s₁ s₂ s₃ s₄ : ℤ) (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1)
    (h₃ : s₃ = 1 ∨ s₃ = -1) (h₄ : s₄ = 1 ∨ s₄ = -1) :
    (∃ f₁ f₂ : ℤ, (f₁ = 1 ∨ f₁ = -1) ∧ (f₂ = 1 ∨ f₂ = -1) ∧ s₁ + s₂ + s₃ + s₄ + f₁ + f₂ = 0) ↔
      ¬ (s₁ = s₂ ∧ s₂ = s₃ ∧ s₃ = s₄) := by
  constructor
  · rintro ⟨f₁, f₂, hf₁, hf₂, h⟩ ⟨e₁, e₂, e₃⟩
    rcases h₁ with rfl | rfl <;> rcases hf₁ with rfl | rfl <;> rcases hf₂ with rfl | rfl <;>
      omega
  · intro h
    refine ⟨if 0 < s₁ + s₂ + s₃ + s₄ then -1 else 1,
      if s₁ + s₂ + s₃ + s₄ < 0 then 1 else -1, by split_ifs <;> simp, by split_ifs <;> simp, ?_⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
      rcases h₄ with rfl | rfl <;> simp_all

variable (L : List (ℕ × Bool))

/-- Lemma 4.1(b) of the written proof. -/
theorem lemma41b (M : ℕ) (σ : ℕ × ℕ → ℤ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (c : ℕ) (hc : c < M)
    (hf : litSat L (fun j => decide (σ (0, j) = -σ (1, 0))) c = false) :
    ∑ i ∈ idxSet L M, clauseRow L c i * σ i ≠ 0 := by
  have e := sum_clauseRow L M c hc (β := ℤ) σ
  simp only [Int.cast_id] at e
  rw [e]
  have hlit : ∀ r < 3, slotSgn L (3 * c + r) * σ (0, slotVar L (3 * c + r)) = σ (1, 0) := by
    intro r hr
    have hr' : decide (σ (0, slotVar L (3 * c + r)) = -σ (1, 0)) ≠
        (L.getD (3 * c + r) (0, true)).2 := by
      intro h'
      have := (litSat_iff L (fun j => decide (σ (0, j) = -σ (1, 0))) c).mpr ⟨r, hr, h'⟩
      rw [hf] at this; exact Bool.false_ne_true this
    unfold slotSgn
    have hA := hσ (0, slotVar L (3 * c + r))
    have hG := hσ (1, 0)
    cases hb : (L.getD (3 * c + r) (0, true)).2 <;> rw [hb] at hr' <;>
      rcases hA with h1 | h1 <;> rcases hG with h2 | h2 <;> rw [h1, h2] at hr' ⊢ <;>
      simp_all
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [hlit 0 (by omega), hlit 1 (by omega), hlit 2 (by omega)]
  rcases hσ (1, 0) with h | h <;> rcases hσ (2, 2 * c) with h' | h' <;>
    rcases hσ (2, 2 * c + 1) with h'' | h'' <;> rw [h, h', h''] <;> norm_num

/-- Lemma 4.1(c) of the written proof (from `yesSign_clause`). -/
theorem lemma41c (h : LitSatisfiable L) :
    ∃ σ : ℕ × ℕ → ℤ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ c < L.length / 3, ∑ i ∈ idxSet L (L.length / 3), clauseRow L c i * σ i = 0 := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨yesSign L τ, yesSign_cases L τ, fun c hc => ?_⟩
  have e := sum_clauseRow L (L.length / 3) c hc (β := ℤ) (yesSign L τ)
  simp only [Int.cast_id] at e
  rw [e]
  exact yesSign_clause L τ c (hτ c hc)

/-! ## Lemma B.1 -/

/-- Needed for Lemma B.1. -/
theorem dot_tMat (w : Fin (25 * (L.length / 3) + 1) → ℝ) :
    w ⬝ᵥ tMat L *ᵥ w = 81 * (w ⬝ᵥ pMat L *ᵥ w) - w 0 * w 0 := by
  have hsingle : w ⬝ᵥ Matrix.single 0 0 (1 : ℝ) *ᵥ w = w 0 * w 0 := by
    rw [single_mulVec]
    simp [dotProduct, Function.update_apply]
  rw [tMat, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, hsingle, smul_eq_mul]

/-- Needed for Lemma B.1. -/
theorem dot_pMat_nonneg (w : Fin (25 * (L.length / 3) + 1) → ℝ) : 0 ≤ w ⬝ᵥ pMat L *ᵥ w := by
  rw [dot_pMat]; positivity

/-- `vᵀ P v = dist(v, ran F)²`, upper bound (proof of Lemma B.1(b)). -/
theorem dot_pMat_le (w : Fin (25 * (L.length / 3) + 1) → ℝ) (p : ℝ × (ℕ × ℕ → ℝ)) :
    w ⬝ᵥ pMat L *ᵥ w ≤ ∑ x, (w x - fVec L (L.length / 3) p.1 p.2 x) ^ 2 := by
  rw [dot_pMat]
  have h1 : qMap L (WithLp.toLp 2 w) = qMap L (WithLp.toLp 2 w - fMap L p) := by
    rw [map_sub, qMap_fMap, sub_zero]
  have h2 := norm_qMap_le L (WithLp.toLp 2 w - fMap L p)
  rw [← h1] at h2
  have h3 : ‖WithLp.toLp 2 w - fMap L p‖ ^ 2 =
      ∑ x, (w x - fVec L (L.length / 3) p.1 p.2 x) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [← h3]
  gcongr

/-- `vᵀ P v = dist(v, ran F)²`, attained (proof of Lemma B.1(b)). -/
theorem exists_dot_pMat_eq (w : Fin (25 * (L.length / 3) + 1) → ℝ) :
    ∃ p : ℝ × (ℕ × ℕ → ℝ),
      w ⬝ᵥ pMat L *ᵥ w = ∑ x, (w x - fVec L (L.length / 3) p.1 p.2 x) ^ 2 := by
  obtain ⟨p, hp⟩ := exists_fMap L (WithLp.toLp 2 w)
  refine ⟨p, ?_⟩
  rw [dot_pMat]
  have h : qMap L (WithLp.toLp 2 w) = WithLp.toLp 2 w - fMap L p := by rw [hp]; abel
  rw [h, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- `T[S] ⪰ 0`: `vᵀ T v ≥ 0` for every real `v` supported on `S` (Appendix B). -/
def TPsdOn (S : Finset (Fin (25 * (L.length / 3) + 1))) : Prop :=
  ∀ v : Fin (25 * (L.length / 3) + 1) → ℝ, (∀ x, x ∉ S → v x = 0) → 0 ≤ v ⬝ᵥ tMat L *ᵥ v

/-- The values `vᵀ P v` over the real `v` supported on `S` with `v_0 = 1`. -/
def muSet (S : Finset (Fin (25 * (L.length / 3) + 1))) : Set ℝ :=
  {r | ∃ v : Fin (25 * (L.length / 3) + 1) → ℝ, (∀ x, x ∉ S → v x = 0) ∧ v 0 = 1 ∧
    r = v ⬝ᵥ pMat L *ᵥ v}

/-- `μ(S)` of Lemma B.1: the infimum of `muSet L S`. -/
noncomputable def mu (S : Finset (Fin (25 * (L.length / 3) + 1))) : ℝ := sInf (muSet L S)

/-- The values `(1 - a)² + ∑_{j ∉ S} F(a, u)_j²` over all `(a, u)`. -/
def objSet (S : Finset (Fin (25 * (L.length / 3) + 1))) : Set ℝ :=
  {r | ∃ p : ℝ × (ℕ × ℕ → ℝ), r = (1 - p.1) ^ 2 +
    ∑ x ∈ univ.filter (fun x => x ∉ S), fVec L (L.length / 3) p.1 p.2 x ^ 2}

variable (S : Finset (Fin (25 * (L.length / 3) + 1)))

/-- Lemma B.1(a) of the written proof. -/
theorem lemmaB1a (h0 : (0 : Fin (25 * (L.length / 3) + 1)) ∉ S) : TPsdOn L S := by
  intro v hv
  rw [dot_tMat, hv 0 h0]
  have := dot_pMat_nonneg L v
  linarith

/-- Needed for `μ(S)` in Lemma B.1. -/
theorem muSet_bddBelow : BddBelow (muSet L S) :=
  ⟨0, by rintro r ⟨v, -, -, rfl⟩; exact dot_pMat_nonneg L v⟩

/-- Needed for `μ(S)` in Lemma B.1 (`v = e_0`). -/
theorem muSet_nonempty (h0 : (0 : Fin (25 * (L.length / 3) + 1)) ∈ S) : (muSet L S).Nonempty := by
  refine ⟨_, Pi.single 0 1, fun x hx => ?_, by simp, rfl⟩
  rw [Pi.single_apply, ite_eq_right_iff.mpr]
  intro hx0; subst hx0; exact absurd h0 hx

/-- Lemma B.1(b) of the written proof, the equivalence. -/
theorem lemmaB1b (h0 : (0 : Fin (25 * (L.length / 3) + 1)) ∈ S) :
    TPsdOn L S ↔ 1 / 81 ≤ mu L S := by
  rw [mu, le_csInf_iff (muSet_bddBelow L S) (muSet_nonempty L S h0)]
  constructor
  · rintro hT r ⟨v, hv, hv0, rfl⟩
    have := hT v hv
    rw [dot_tMat, hv0] at this
    linarith
  · intro h v hv
    rw [dot_tMat]
    by_cases hz : v 0 = 0
    · rw [hz]; have := dot_pMat_nonneg L v; linarith
    · set t := (v 0)⁻¹
      have hw := h _ ⟨t • v, fun x hx => by simp [hv x hx], by simp [t, hz], rfl⟩
      rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hw
      have ht1 : t * v 0 = 1 := inv_mul_cancel₀ hz
      have ht : t * t * (v 0 * v 0) = 1 := by
        calc t * t * (v 0 * v 0) = (t * v 0) * (t * v 0) := by ring
          _ = 1 := by rw [ht1]; ring
      have hpos : 0 < v 0 * v 0 := mul_self_pos.mpr hz
      nlinarith

/-- Proof of Lemma B.1(b), the inequality `μ(S) ≥ min_{a,u} [...]` for one `v`. -/
theorem lemmaB1b_ge (h0 : (0 : Fin (25 * (L.length / 3) + 1)) ∈ S)
    (v : Fin (25 * (L.length / 3) + 1) → ℝ) (hv : ∀ x, x ∉ S → v x = 0) (hv0 : v 0 = 1) :
    ∃ p : ℝ × (ℕ × ℕ → ℝ), (1 - p.1) ^ 2 +
      ∑ x ∈ univ.filter (fun x => x ∉ S), fVec L (L.length / 3) p.1 p.2 x ^ 2 ≤
      v ⬝ᵥ pMat L *ᵥ v := by
  obtain ⟨p, hp⟩ := exists_dot_pMat_eq L v
  refine ⟨p, ?_⟩
  rw [hp, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
  have hS : (1 - p.1) ^ 2 ≤ ∑ x ∈ univ.filter (fun x => x ∈ S),
      (v x - fVec L (L.length / 3) p.1 p.2 x) ^ 2 := by
    have := single_le_sum (f := fun x => (v x - fVec L (L.length / 3) p.1 p.2 x) ^ 2)
      (fun x _ => sq_nonneg _) (mem_filter.mpr ⟨mem_univ _, h0⟩)
    simp only [hv0, Fin.val_zero] at this
    rwa [fVec_zero] at this
  have hN : ∑ x ∈ univ.filter (fun x => x ∉ S), fVec L (L.length / 3) p.1 p.2 x ^ 2 =
      ∑ x ∈ univ.filter (fun x => x ∉ S), (v x - fVec L (L.length / 3) p.1 p.2 x) ^ 2 :=
    sum_congr rfl fun x hx => by rw [hv x (mem_filter.mp hx).2]; ring
  linarith

/-- Proof of Lemma B.1(b), the inequality `μ(S) ≤ min_{a,u} [...]` for one `(a, u)`. -/
theorem lemmaB1b_le (h0 : (0 : Fin (25 * (L.length / 3) + 1)) ∈ S) (p : ℝ × (ℕ × ℕ → ℝ)) :
    ∃ v : Fin (25 * (L.length / 3) + 1) → ℝ, (∀ x, x ∉ S → v x = 0) ∧ v 0 = 1 ∧
      v ⬝ᵥ pMat L *ᵥ v ≤ (1 - p.1) ^ 2 +
        ∑ x ∈ univ.filter (fun x => x ∉ S), fVec L (L.length / 3) p.1 p.2 x ^ 2 := by
  set F := fun x : Fin (25 * (L.length / 3) + 1) => fVec L (L.length / 3) p.1 p.2 x
  refine ⟨fun x => if x = 0 then 1 else if x ∈ S then F x else 0, fun x hx => ?_, by simp, ?_⟩
  · have : x ≠ 0 := by rintro rfl; exact hx h0
    simp [this, hx]
  refine (dot_pMat_le L _ p).trans (le_of_eq ?_)
  rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
  congr 1
  · rw [sum_eq_single_of_mem 0 (mem_filter.mpr ⟨mem_univ _, h0⟩)]
    · simp only [ite_true]
      have := fVec_zero L p.1 p.2
      simp only [Fin.val_zero]
      rw [this]
    · intro x hx hx0
      simp [hx0, (mem_filter.mp hx).2, F]
  · refine sum_congr rfl fun x hx => ?_
    have hxS := (mem_filter.mp hx).2
    have : x ≠ 0 := by rintro rfl; exact hxS h0
    simp [this, hxS, F]

/-- Lemma B.1(b) of the written proof, the identity of the two minima, here as infima. -/
theorem lemmaB1b_eq (h0 : (0 : Fin (25 * (L.length / 3) + 1)) ∈ S) :
    mu L S = sInf (objSet L S) := by
  have hobd : BddBelow (objSet L S) :=
    ⟨0, by rintro r ⟨p, rfl⟩; exact add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)⟩
  have hone : (objSet L S).Nonempty := ⟨_, 0, rfl⟩
  apply le_antisymm
  · refine le_csInf hone ?_
    rintro r ⟨p, rfl⟩
    obtain ⟨v, hv, hv0, hle⟩ := lemmaB1b_le L S h0 p
    exact (csInf_le (muSet_bddBelow L S) ⟨v, hv, hv0, rfl⟩).trans hle
  · refine le_csInf (muSet_nonempty L S h0) ?_
    rintro r ⟨v, hv, hv0, rfl⟩
    obtain ⟨p, hle⟩ := lemmaB1b_ge L S h0 v hv hv0
    exact (csInf_le hobd ⟨p, rfl⟩).trans hle

/-- Lemma B.1(c) of the written proof. -/
theorem lemmaB1c (S' : Finset (Fin (25 * (L.length / 3) + 1))) (hSS : S ⊆ S')
    (h0 : (0 : Fin (25 * (L.length / 3) + 1)) ∈ S) : mu L S' ≤ mu L S := by
  refine csInf_le_csInf (muSet_bddBelow L S') (muSet_nonempty L S h0) ?_
  rintro r ⟨v, hv, hv0, rfl⟩
  exact ⟨v, fun x hx => hv x fun h => hx (hSS h), hv0, rfl⟩

/-- Lemma B.1(c) of the written proof, for `T[S] ⪰ 0`. -/
theorem lemmaB1c_psd (S' : Finset (Fin (25 * (L.length / 3) + 1))) (hSS : S ⊆ S')
    (h : TPsdOn L S') : TPsdOn L S :=
  fun v hv => h v fun x hx => hv x fun h => hx (hSS h)

/-- Lemma B.1(d) of the written proof. -/
theorem lemmaB1d (h0 : (0 : Fin (25 * (L.length / 3) + 1)) ∈ S) (j : ℕ)
    (hj : j < 12 * (L.length / 3))
    (h1 : (⟨2 * j + 1, by omega⟩ : Fin (25 * (L.length / 3) + 1)) ∉ S)
    (h2 : (⟨2 * j + 2, by omega⟩ : Fin (25 * (L.length / 3) + 1)) ∉ S) :
    2 / 3 ≤ mu L S := by
  refine le_csInf (muSet_nonempty L S h0) ?_
  rintro r ⟨v, hv, hv0, rfl⟩
  obtain ⟨p, hle⟩ := lemmaB1b_ge L S h0 v hv hv0
  obtain ⟨f1, f2⟩ := fVec_pair L p.1 p.2 j hj
  set x1 : Fin (25 * (L.length / 3) + 1) := ⟨2 * j + 1, by omega⟩ with hx1
  set x2 : Fin (25 * (L.length / 3) + 1) := ⟨2 * j + 2, by omega⟩ with hx2
  have hne : x1 ≠ x2 := by simp [x1, x2]
  have hsub : ({x1, x2} : Finset (Fin (25 * (L.length / 3) + 1))) ⊆
      univ.filter (fun x => x ∉ S) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h1, h2]
  have : fVec L (L.length / 3) p.1 p.2 x1 ^ 2 + fVec L (L.length / 3) p.1 p.2 x2 ^ 2 ≤
      ∑ x ∈ univ.filter (fun x => x ∉ S), fVec L (L.length / 3) p.1 p.2 x ^ 2 := by
    have e := sum_pair (f := fun x : Fin (25 * (L.length / 3) + 1) =>
      fVec L (L.length / 3) p.1 p.2 x ^ 2) hne
    rw [← e]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  simp only [x1, x2, f1, f2] at this
  nlinarith [sq_nonneg (p.1 - 1 / 3), sq_nonneg (p.2 (pairIdx L (L.length / 3) (2 * j + 1)))]

/-! ## Lemma B.2 -/

/-- `(C w)_c`: the signed variables of clause `c`, `g` and its two private indices. -/
def cRow (c : ℕ) (w : ℕ × ℕ → ℝ) : ℝ :=
  (∑ r ∈ range 3, (slotSgn L (3 * c + r) : ℝ) * w (0, slotVar L (3 * c + r))) + w (1, 0) +
    w (2, 2 * c) + w (2, 2 * c + 1)

/-- `r_cᵀ w`: the signed variables of clause `c` and `g`. -/
def rRow (c : ℕ) (w : ℕ × ℕ → ℝ) : ℝ :=
  (∑ r ∈ range 3, (slotSgn L (3 * c + r) : ℝ) * w (0, slotVar L (3 * c + r))) + w (1, 0)

/-- `Γ(w) = ∑_i d_i (1 - |w_i|)² + ∑_c (C w)_c²` of Appendix B, the first sum written over the
`12 M` pairs. -/
def gammaObj (M : ℕ) (w : ℕ × ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (12 * M), (1 - |w (pairIdx L M (2 * j + 1))|) ^ 2 +
    ∑ c ∈ range M, cRow L c w ^ 2

/-- The objective `∑_j d_j (1 - σ_j w_j)² + (1/3) ∑_c (r_cᵀ w + s_c)²` of Lemma B.2, the first sum
over the variables and `g` written over the `4 M` slot pairs and pairs of `g`. -/
noncomputable def phiObj (M : ℕ) (σ : ℕ × ℕ → ℝ) (s : ℕ → ℝ) (w : ℕ × ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (4 * M), (1 - σ (pairIdx L M (2 * j + 1)) * w (pairIdx L M (2 * j + 1))) ^ 2 +
    (1 / 3) * ∑ c ∈ range M, (rRow L c w + s c) ^ 2

/-- `(C w)_c` is the row `C_c` of `Rows` applied to `w` (Section 4.2 of the written proof). -/
theorem cRow_eq (M c : ℕ) (hc : c < M) (w : ℕ × ℕ → ℝ) :
    ∑ i ∈ idxSet L M, (clauseRow L c i : ℝ) * w i = cRow L c w :=
  sum_clauseRow L M c hc w

/-- The pairs grouped as in the proof of Lemma B.2. -/
theorem sum_pairs_split (M : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (12 * M), f j = ∑ j ∈ range (4 * M), f j +
      ∑ c ∈ range M, (f (4 * M + 2 * c) + f (4 * M + 2 * c + 1)) +
      ∑ t ∈ range (6 * M), f (6 * M + t) := by
  rw [show 12 * M = 4 * M + 2 * M + 6 * M by ring, sum_range_add, sum_range_add,
    sum_range_mul_split 2 M]
  simp only [sum_range_succ, sum_range_zero, zero_add, add_zero,
    show 4 * M + 2 * M = 6 * M by ring, ← add_assoc]

/-- Proof of Lemma B.2, the private pair of a clause. -/
theorem priv_bound (q d₁ d₂ : ℝ) : q ^ 2 / 3 ≤ d₁ ^ 2 + d₂ ^ 2 + (q + d₁ + d₂) ^ 2 := by
  nlinarith [sq_nonneg (d₁ + q / 3), sq_nonneg (d₂ + q / 3), sq_nonneg (d₁ + d₂ + 2 * q / 3)]

/-- Proof of Lemma B.2, `(1 - |w|)² = min_{t = ±1} (w - t)²`. -/
theorem abs_sq_le (x t : ℝ) (ht : t = 1 ∨ t = -1) : (1 - |x|) ^ 2 ≤ (x - t) ^ 2 := by
  rcases ht with rfl | rfl <;> rcases le_or_gt 0 x with h | h <;>
    simp only [abs_of_nonneg, abs_of_neg, h] <;> nlinarith [abs_nonneg x]

/-- The sign of a real number, `1` at `0`; used for Lemma B.2. -/
noncomputable def sgnR (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- Proof of Lemma B.2, the choice `t = ±1` for the private indices. -/
theorem sgnR_sq (x : ℝ) : (1 - |x|) ^ 2 = (x - sgnR x) ^ 2 := by
  unfold sgnR
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (by linarith)]; ring

/-- Proof of Lemma B.2. -/
theorem sgnR_cases (x : ℝ) : sgnR x = 1 ∨ sgnR x = -1 := by
  unfold sgnR; split_ifs <;> simp

/-- Proof of Lemma B.2, the choice `σ_j = ±1` for the variables and `g`. -/
theorem sgnR_mul (x : ℝ) : (1 - |x|) ^ 2 = (1 - sgnR x * x) ^ 2 := by
  unfold sgnR
  split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · rw [abs_of_neg (by linarith)]; ring

/-- The first index of a slot pair or a pair of `g` (proof of Lemma B.2). -/
theorem pairIdx_fst_lt4 (j : ℕ) (hj : j < 4 * (L.length / 3)) :
    (pairIdx L (L.length / 3) (2 * j + 1)).1 = 0 ∨
      (pairIdx L (L.length / 3) (2 * j + 1)).1 = 1 := by
  by_cases h : j < 3 * (L.length / 3)
  · left; rw [pairIdx_slot L _ j h]
  · right
    have := pairIdx_g L (L.length / 3) (j - 3 * (L.length / 3)) (by omega)
    rw [show 3 * (L.length / 3) + (j - 3 * (L.length / 3)) = j by omega] at this
    rw [this]

/-- Lemma B.2 of the written proof, `min Φ ≤ Γ(w)`. -/
theorem lemmaB2_le (w : ℕ × ℕ → ℝ) :
    ∃ σ : ℕ × ℕ → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧ ∃ s : ℕ → ℝ,
      (∀ c, s c = 2 ∨ s c = 0 ∨ s c = -2) ∧
      phiObj L (L.length / 3) σ s w ≤ gammaObj L (L.length / 3) w := by
  set M := L.length / 3 with hM
  refine ⟨fun i => sgnR (w i), fun i => sgnR_cases _,
    fun c => sgnR (w (2, 2 * c)) + sgnR (w (2, 2 * c + 1)), fun c => ?_, ?_⟩
  · dsimp only
    rcases sgnR_cases (w (2, 2 * c)) with h | h <;> rcases sgnR_cases (w (2, 2 * c + 1)) with
      h' | h' <;> rw [h, h'] <;> norm_num
  unfold phiObj gammaObj
  rw [sum_pairs_split M]
  have hpriv : ∀ c ∈ range M, (1 / 3) * (rRow L c w + (sgnR (w (2, 2 * c)) +
      sgnR (w (2, 2 * c + 1)))) ^ 2 ≤
      (1 - |w (pairIdx L M (2 * (4 * M + 2 * c) + 1))|) ^ 2 +
      (1 - |w (pairIdx L M (2 * (4 * M + 2 * c + 1) + 1))|) ^ 2 + cRow L c w ^ 2 := by
    intro c hc
    have hc' := mem_range.mp hc
    rw [pairIdx_priv L M _ (by omega),
      show 4 * M + 2 * c + 1 = 4 * M + (2 * c + 1) by ring, pairIdx_priv L M _ (by omega),
      sgnR_sq, sgnR_sq]
    have := priv_bound (rRow L c w + (sgnR (w (2, 2 * c)) + sgnR (w (2, 2 * c + 1))))
      (w (2, 2 * c) - sgnR (w (2, 2 * c))) (w (2, 2 * c + 1) - sgnR (w (2, 2 * c + 1)))
    have e : cRow L c w = rRow L c w + (sgnR (w (2, 2 * c)) + sgnR (w (2, 2 * c + 1))) +
        (w (2, 2 * c) - sgnR (w (2, 2 * c))) + (w (2, 2 * c + 1) - sgnR (w (2, 2 * c + 1))) := by
      unfold cRow rRow; ring
    rw [e]; linarith
  have hfirst : ∑ j ∈ range (4 * M), (1 - sgnR (w (pairIdx L M (2 * j + 1))) *
      w (pairIdx L M (2 * j + 1))) ^ 2 =
      ∑ j ∈ range (4 * M), (1 - |w (pairIdx L M (2 * j + 1))|) ^ 2 :=
    sum_congr rfl fun j _ => (sgnR_mul _).symm
  have hdum : 0 ≤ ∑ t ∈ range (6 * M), (1 - |w (pairIdx L M (2 * (6 * M + t) + 1))|) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hp := sum_le_sum hpriv
  rw [← mul_sum] at hp
  rw [hfirst]
  simp only [sum_add_distrib] at hp ⊢
  linarith

/-- The signs `t₁ = tOf s 0`, `t₂ = tOf s 1` of the proof of Lemma B.2: `(1, 1)` for `s = 2`,
`(-1, -1)` for `s = -2` and `(1, -1)` otherwise. -/
noncomputable def tOf (s : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (if s = -2 then -1 else 1) else (if s = 2 then 1 else -1)

/-- The minimizer `w` in the proof of Lemma B.2: `w'` at the variables and `g`,
`t_k - (r_cᵀ w' + s_c) / 3` at the private index `(2, 2 c + k)`, and `1` at the dummies. -/
noncomputable def wOf (s : ℕ → ℝ) (w' : ℕ × ℕ → ℝ) (i : ℕ × ℕ) : ℝ :=
  if i.1 = 2 then tOf (s (i.2 / 2)) (i.2 % 2) - (rRow L (i.2 / 2) w' + s (i.2 / 2)) / 3
  else if i.1 = 3 then 1 else w' i

/-- Lemma B.2 of the written proof, `min Γ ≤ Φ(σ, s, w')`. -/
theorem lemmaB2_ge (σ : ℕ × ℕ → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (s : ℕ → ℝ)
    (hs : ∀ c, s c = 2 ∨ s c = 0 ∨ s c = -2) (w' : ℕ × ℕ → ℝ) :
    ∃ w : ℕ × ℕ → ℝ, gammaObj L (L.length / 3) w ≤ phiObj L (L.length / 3) σ s w' := by
  set M := L.length / 3 with hM
  refine ⟨wOf L s w', ?_⟩
  unfold phiObj gammaObj
  rw [sum_pairs_split M]
  have hr : ∀ c, rRow L c (wOf L s w') = rRow L c w' := fun c => by
    simp [rRow, wOf]
  have hfirst : ∀ j ∈ range (4 * M), (1 - |wOf L s w' (pairIdx L M (2 * j + 1))|) ^ 2 ≤
      (1 - σ (pairIdx L M (2 * j + 1)) * w' (pairIdx L M (2 * j + 1))) ^ 2 := by
    intro j hj
    have h01 := pairIdx_fst_lt4 L j (by rw [← hM]; exact mem_range.mp hj)
    rw [← hM] at h01
    have : wOf L s w' (pairIdx L M (2 * j + 1)) = w' (pairIdx L M (2 * j + 1)) := by
      unfold wOf; rcases h01 with h | h <;> simp [h]
    rw [this]
    set x := w' (pairIdx L M (2 * j + 1))
    rcases hσ (pairIdx L M (2 * j + 1)) with h | h <;> rw [h] <;>
      rcases le_or_gt 0 x with hx | hx <;>
      simp only [abs_of_nonneg, abs_of_neg, hx] <;> nlinarith
  have hpriv : ∀ c ∈ range M,
      (1 - |wOf L s w' (pairIdx L M (2 * (4 * M + 2 * c) + 1))|) ^ 2 +
      (1 - |wOf L s w' (pairIdx L M (2 * (4 * M + 2 * c + 1) + 1))|) ^ 2 +
      cRow L c (wOf L s w') ^ 2 ≤ (1 / 3) * (rRow L c w' + s c) ^ 2 := by
    intro c hc
    have hc' := mem_range.mp hc
    rw [pairIdx_priv L M _ (by omega),
      show 4 * M + 2 * c + 1 = 4 * M + (2 * c + 1) by ring, pairIdx_priv L M _ (by omega)]
    have e1 : wOf L s w' (2, 2 * c) = tOf (s c) 0 - (rRow L c w' + s c) / 3 := by
      simp [wOf, show 2 * c / 2 = c by omega]
    have e2 : wOf L s w' (2, 2 * c + 1) = tOf (s c) 1 - (rRow L c w' + s c) / 3 := by
      simp [wOf, show (2 * c + 1) / 2 = c by omega, show (2 * c + 1) % 2 = 1 by omega]
    have ec : cRow L c (wOf L s w') = rRow L c (wOf L s w') + wOf L s w' (2, 2 * c) +
        wOf L s w' (2, 2 * c + 1) := by unfold cRow rRow; ring
    rw [ec, hr, e1, e2]
    have ht0 : tOf (s c) 0 = 1 ∨ tOf (s c) 0 = -1 := by unfold tOf; split_ifs <;> simp
    have ht1 : tOf (s c) 1 = 1 ∨ tOf (s c) 1 = -1 := by unfold tOf; split_ifs <;> simp
    have hsum : tOf (s c) 0 + tOf (s c) 1 = s c := by
      unfold tOf; rcases hs c with h | h | h <;> rw [h] <;> norm_num
    have b0 := abs_sq_le (tOf (s c) 0 - (rRow L c w' + s c) / 3) _ ht0
    have b1 := abs_sq_le (tOf (s c) 1 - (rRow L c w' + s c) / 3) _ ht1
    have : rRow L c w' + (tOf (s c) 0 - (rRow L c w' + s c) / 3) +
        (tOf (s c) 1 - (rRow L c w' + s c) / 3) = (rRow L c w' + s c) / 3 := by
      linarith
    rw [this]
    nlinarith
  have hdum : ∀ t ∈ range (6 * M),
      (1 - |wOf L s w' (pairIdx L M (2 * (6 * M + t) + 1))|) ^ 2 = 0 := by
    intro t ht
    have ht' := mem_range.mp ht
    have hk := (kind_of M (2 * (6 * M + t) + 1)).2.2.2.1 (by omega) (by omega)
    simp [wOf, pairIdx, hk.1]
  rw [sum_eq_zero hdum, add_zero]
  have h1 := sum_le_sum hfirst
  have h2 := sum_le_sum hpriv
  rw [← mul_sum] at h2
  simp only [sum_add_distrib] at h2 ⊢
  linarith

end FactorWidthTwoPptChannelCompositions.Gap
