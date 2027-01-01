/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Channel.Params
public import FactorWidthTwoPptChannelCompositions.Channel.Identity
public import FactorWidthTwoPptChannelCompositions.Encoding.Positive
public import FactorWidthTwoPptChannelCompositions.Gap.Main
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.Star.Real

/-! # Correctness of the map of Theorem C

Section 5 of the written proof ("Properties in all cases", "YES", "NO"), for a literal list with
at least one clause and constants with the properties of `encode_constants` and of the
approximations of `α` (`Good`): the rational output `mainInst` is the pair of triples of
Lemma 3.4 for `X̄ = Y / y` with the parameters of the map, these triples have the properties
`EncodingProps`, so the output satisfies the promise, has composite TCP width at most `k` for a
satisfiable list, and greater than `(1 + 1/256) k` for a list in which every assignment satisfies
at most `15/16` of the clauses. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions.Channel

open Matrix
open scoped ENNReal

/-- The last conjunct of `encode_constants`, for fixed constants `c₀, κ, C₁₁, C₁₃, C₆`. -/
def EncHyp (S : Seed) (c₀ : ℚ) (κ C₁₁ C₁₃ : ℕ) (C₆ : ℝ) : Prop :=
    ∀ (n : ℕ), 1 ≤ n → ∀ (Xb : Matrix (Fin n) (Fin n) ℝ), Xb.PosSemidef → (∀ a, Xb a a ≤ 1) →
    ∀ τ : ℝ, 0 < τ → τ * C₁₃ ≤ 1 →
    ∀ α' : ℝ, S.α ≤ α' → α' ≤ S.α + (τ ^ (2 * S.m + 1)) ^ 2 →
    ∀ (ν ε : ℝ) (g g' : Idx n S.m → ℝ), 0 ≤ ν → ν * (8 * C₁₁) ≤ (τ ^ (2 * S.m + 1)) ^ 5 →
    0 < ε → ε * (8 * C₁₁) ≤ (τ ^ (2 * S.m + 1)) ^ 5 → (∀ j, 0 < g j) → (∀ j, 0 < g' j) →
    (∀ j, 1 - ν ≤ colSum (encA S n (τ ^ (2 * S.m + 1)) (c₀ / n)) j * g j ^ 2 ∧
      colSum (encA S n (τ ^ (2 * S.m + 1)) (c₀ / n)) j * g j ^ 2 ≤ 1) →
    (∀ j, 1 - ν ≤ fVec (encD S n Xb (τ ^ (2 * S.m + 1)) α' (c₀ / n) κ) g j * g' j ^ 2 ∧
      fVec (encD S n Xb (τ ^ (2 * S.m + 1)) α' (c₀ / n) κ) g j * g' j ^ 2 ≤ 1) →
    EncodingProps S.m n Xb (C₆ * n ^ 4 * τ)
      (finalOuter S n (τ ^ (2 * S.m + 1)) (c₀ / n) g ε)
      (finalInner S n Xb (τ ^ (2 * S.m + 1)) α' (c₀ / n) κ g g' ε)

/-- The properties of the constants used by the map: those of `encode_constants`, the natural number
`K.C₆` as an upper bound of the real constant `C₆`, and the approximation property of `K.f`. -/
structure Good (S : Seed) (K : Consts) (C₆ : ℝ) : Prop where
  /-- `c₀` is positive. -/
  c₀_pos : 0 < K.c₀
  /-- `C₁₁` is positive. -/
  C₁₁_pos : 0 < K.C₁₁
  /-- `C₁₃` is positive. -/
  C₁₃_pos : 0 < K.C₁₃
  /-- The real constant `C₆` is nonnegative. -/
  C₆_nonneg : 0 ≤ C₆
  /-- `K.C₆` is an upper bound of `C₆`. -/
  C₆_le : C₆ ≤ K.C₆
  /-- `c₀² ≤ α`. -/
  c₀_sq : (K.c₀ : ℝ) ^ 2 ≤ S.α
  /-- `α ≤ f j ≤ α + 1/(j+1)`. -/
  f_spec : ∀ j : ℕ, S.α ≤ K.f j ∧ (K.f j : ℝ) ≤ S.α + 1 / (j + 1)
  /-- The encoding with these constants. -/
  enc : EncHyp S K.c₀ K.κ K.C₁₁ K.C₁₃ C₆

variable (S : Seed) (K : Consts)

/-- The rational matrix `X̄` of order `n`. -/
def xbQ (L : List (ℕ × Bool)) : Fin (nOf S L) → Fin (nOf S L) → ℚ := fun a b => xQ S L a b

/-- The first triple of Lemma 3.4 for the parameters of the map. -/
def T1 (L : List (ℕ × Bool)) : DOCTriple (2 * S.m * nOf S L) :=
  finalOuter S (nOf S L) (tQ S K L) (sQ S K L)
    (gR S (nOf S L) (tQ S K L) (sQ S K L) (nuQ S K L)) (nuQ S K L)

/-- The second triple of Lemma 3.4 for the parameters of the map. -/
def T2 (L : List (ℕ × Bool)) : DOCTriple (2 * S.m * nOf S L) :=
  finalInner S (nOf S L) (xbR (xbQ S L)) (tQ S K L) (alphaQ S K L) (sQ S K L) K.κ
    (gR S (nOf S L) (tQ S K L) (sQ S K L) (nuQ S K L))
    (gpR S (nOf S L) (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) K.κ (xbQ S L)) (nuQ S K L)

variable {S K}

/-! ## The copies -/

/-- Step 1 of the map of Theorem C: the shift of the copies exceeds every variable. -/
theorem lt_vBound (L : List (ℕ × Bool)) : ∀ l ∈ L, l.1 < vBound L := by
  intro l hl
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := Prod.fst) hl)
  unfold vBound; omega

/-- Step 1 of the map of Theorem C: the number of clauses of the copies. -/
theorem mOf_eq (L : List (ℕ × Bool)) (h3 : L.length % 3 = 0) :
    mOf S L = S.m * (L.length / 3) := by
  unfold mOf copies
  rw [length_litCopies, Nat.mul_div_assoc _ (Nat.dvd_of_mod_eq_zero h3)]

/-- Step 1 of the map of Theorem C: the copies are again a list of clauses. -/
theorem copies_mod (L : List (ℕ × Bool)) (h3 : L.length % 3 = 0) :
    (copies S L).length % 3 = 0 := by
  unfold copies
  rw [length_litCopies]
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h3) _)

/-- Step 1 of the map of Theorem C (`M = m M₁ ≥ m`), used for (P4). -/
theorem m_le_mOf (L : List (ℕ × Bool)) (h3 : L.length % 3 = 0) (hM : 1 ≤ L.length / 3) :
    S.m ≤ mOf S L := by
  rw [mOf_eq L h3]; exact Nat.le_mul_of_pos_right _ hM

/-- `X̄ = Y / y` (step 1 of the map). -/
theorem xbR_eq (L : List (ℕ × Bool)) :
    xbR (xbQ S L) = (1 / (yOf S L : ℝ)) • ((yMat (copies S L)).map ((↑) : ℚ → ℝ)) := by
  ext a b
  simp [xbR, xbQ, xQ, yMat, div_eq_inv_mul]

/-- Step 1 of the map of Theorem C: `X̄` is positive semidefinite. -/
theorem xbR_posSemidef (L : List (ℕ × Bool)) : (xbR (xbQ S L)).PosSemidef := by
  rw [xbR_eq]
  exact (yMat_posSemidef _).smul (by unfold yOf; positivity)

/-- Step 1 of the map of Theorem C: the diagonal of `X̄` is at most `1`. -/
theorem xbR_diag_le (L : List (ℕ × Bool)) (a : Fin (nOf S L)) : xbR (xbQ S L) a a ≤ 1 := by
  have h := yEntry_diag (copies S L) a
  have hy : (0 : ℝ) < yOf S L := by unfold yOf; positivity
  simp only [xbR, xbQ, xQ, Matrix.of_apply]
  push_cast
  rw [div_le_one hy]
  have h2 : yEntry (copies S L) a a ≤ ((yOf S L : ℕ) : ℤ) := by
    unfold yOf mOf; push_cast; omega
  exact_mod_cast h2

/-- Step 5 of the map of Theorem C: the filter `g` is given by `invSqrtApprox`. -/
theorem gC_eq (t s ν : ℚ) (n : ℕ) (y : Code S.m) :
    gC S t s ν n y = invSqrtApprox (cC S t s n y) ν := by
  unfold gC cC gMain gAux; split_ifs <;> rfl

/-! ## The triples of Lemma 3.4 -/

/-- Steps 2–5 of the map of Theorem C: with the parameters of the map, the hypotheses of
`encode_constants` hold, so the two triples have the properties `EncodingProps`. -/
theorem encodingProps_T (L : List (ℕ × Bool)) {C₆ : ℝ} (hK : Good S K C₆) :
    EncodingProps S.m (nOf S L) (xbR (xbQ S L)) (C₆ * (nOf S L : ℝ) ^ 4 * (tauQ S K L : ℝ))
      (T1 S K L) (T2 S K L) := by
  set n := nOf S L with hn
  have hn1 : 1 ≤ n := by simp [hn, nOf]
  have hT1 : 1 ≤ bigT S K L := by
    unfold bigT yOf; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hC13 : (1 : ℝ) ≤ K.C₁₃ := by exact_mod_cast hK.C₁₃_pos
  have hT1' : (1 : ℝ) ≤ bigT S K L := by exact_mod_cast hT1
  set P : ℝ := ((K.C₁₃ * bigT S K L : ℕ) : ℝ) with hP
  have hP' : P = K.C₁₃ * bigT S K L := by rw [hP]; push_cast; ring
  have hP1 : 1 ≤ P := by rw [hP']; nlinarith
  have htau : (tauQ S K L : ℝ) = 1 / P := by simp [tauQ, hP]
  have htq : ((tQ S K L : ℚ) : ℝ) = (tauQ S K L : ℝ) ^ (2 * S.m + 1) := by simp [tQ]
  have hsq : ((sQ S K L : ℚ) : ℝ) = (K.c₀ : ℝ) / (n : ℝ) := by simp [sQ, hn]
  have hτ0 : 0 < (tauQ S K L : ℝ) := by rw [htau]; positivity
  have hτ1 : (tauQ S K L : ℝ) ≤ 1 := by rw [htau, div_le_one (by positivity)]; exact hP1
  have hτC : (tauQ S K L : ℝ) * K.C₁₃ ≤ 1 := by
    rw [htau, hP', one_div_mul_eq_div, div_le_one (by positivity)]; nlinarith
  set t : ℝ := (tauQ S K L : ℝ) ^ (2 * S.m + 1) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := pow_le_one₀ hτ0.le hτ1
  have hC11 : (1 : ℝ) ≤ K.C₁₁ := by exact_mod_cast hK.C₁₁_pos
  have hnu : ((nuQ S K L : ℚ) : ℝ) = t ^ 5 / (8 * K.C₁₁) := by simp [nuQ, htq, ht]
  have hnu8 : ((nuQ S K L : ℚ) : ℝ) * (8 * K.C₁₁) ≤ t ^ 5 := by
    rw [hnu, div_mul_cancel₀ _ (by positivity)]
  have hnu0' : (0 : ℝ) < (nuQ S K L : ℚ) := by rw [hnu]; positivity
  have hnu1' : ((nuQ S K L : ℚ) : ℝ) ≤ 1 := by
    rw [hnu, div_le_one (by positivity)]
    have : t ^ 5 ≤ 1 := pow_le_one₀ ht0.le ht1
    linarith
  have hnu0 : 0 < nuQ S K L := by exact_mod_cast hnu0'
  have hnu1 : nuQ S K L ≤ 1 := by exact_mod_cast hnu1'
  -- `α'`
  obtain ⟨hαlo, hαhi⟩ := hK.f_spec (jOf S K L)
  have hj : ((jOf S K L : ℕ) : ℝ) = P ^ (2 * (2 * S.m + 1)) := by simp [jOf, hP]
  have hj1 : (1 : ℝ) ≤ (jOf S K L : ℕ) := by rw [hj]; exact one_le_pow₀ hP1
  have ht2 : t ^ 2 = 1 / ((jOf S K L : ℕ) : ℝ) := by
    rw [hj, ht, htau, ← pow_mul, _root_.one_div_pow, mul_comm]
  have hαhi' : ((alphaQ S K L : ℚ) : ℝ) ≤ S.α + t ^ 2 := by
    have h1 : 1 / (((jOf S K L : ℕ) : ℝ) + 1) ≤ 1 / ((jOf S K L : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [ht2, show alphaQ S K L = K.f (jOf S K L) from rfl]
    linarith
  have hαlo' : S.α ≤ ((alphaQ S K L : ℚ) : ℝ) := hαlo
  have hα0 : 0 ≤ ((alphaQ S K L : ℚ) : ℝ) := le_trans S.α_pos.le hαlo'
  -- `t`, `s`
  have htq0 : (0 : ℝ) < (tQ S K L : ℚ) := by rw [htq]; exact ht0
  have hsq0 : (0 : ℝ) ≤ (sQ S K L : ℚ) := by
    rw [hsq]; have := hK.c₀_pos; positivity
  -- the filters `g`
  have hcpos : ∀ j : Idx n S.m, 0 < cC S (tQ S K L) (sQ S K L) n (toCode S j) := by
    intro j
    have := Positive.colSum_encA_pos S n htq0 hsq0 j
    rw [colSum_encA_eq] at this
    exact_mod_cast this
  have hg : ∀ j : Idx n S.m, 0 < gR S n (tQ S K L) (sQ S K L) (nuQ S K L) j ∧
      (1 - ((nuQ S K L : ℚ) : ℝ) ≤ colSum (encA S n (tQ S K L) (sQ S K L)) j *
        gR S n (tQ S K L) (sQ S K L) (nuQ S K L) j ^ 2 ∧
      colSum (encA S n (tQ S K L) (sQ S K L)) j *
        gR S n (tQ S K L) (sQ S K L) (nuQ S K L) j ^ 2 ≤ 1) := by
    intro j
    obtain ⟨a, b, c⟩ := invSqrtApprox_spec (hcpos j) hnu0 hnu1
    simp only [gR, gC_eq, colSum_encA_eq]
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩
  -- the filters `g'`
  have hR : ((n : ℝ) - 1) * ((sQ S K L : ℚ) : ℝ) ^ 2 ≤ ((alphaQ S K L : ℚ) : ℝ) := by
    rw [hsq]; exact Positive.encR_cond hn1 (le_trans hK.c₀_sq hαlo')
  have hfpos : ∀ j : Idx n S.m,
      0 < fC S (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) n K.κ
        (xbQ S L (blk S j) (blk S j)) (toCode S j) := by
    intro j
    have h0 := Positive.encD_nonneg S n (xbR_posSemidef L) K.κ htq0 hsq0 hα0 hR
    have := Positive.fVec_pos_of h0 (gR S n (tQ S K L) (sQ S K L) (nuQ S K L)) j
      (Positive.encD_self_pos _ _ _ _ _ _ _ _) (hg j).1.ne'
    rw [fVec_encD_eq] at this
    exact_mod_cast this
  have hgp : ∀ j : Idx n S.m,
      0 < gpR S n (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) K.κ (xbQ S L) j ∧
      (1 - ((nuQ S K L : ℚ) : ℝ) ≤ fVec (encD S n (xbR (xbQ S L)) (tQ S K L) (alphaQ S K L)
          (sQ S K L) K.κ) (gR S n (tQ S K L) (sQ S K L) (nuQ S K L)) j *
        gpR S n (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) K.κ (xbQ S L) j ^ 2 ∧
      fVec (encD S n (xbR (xbQ S L)) (tQ S K L) (alphaQ S K L)
          (sQ S K L) K.κ) (gR S n (tQ S K L) (sQ S K L) (nuQ S K L)) j *
        gpR S n (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) K.κ (xbQ S L) j ^ 2 ≤ 1) := by
    intro j
    obtain ⟨a, b, c⟩ := invSqrtApprox_spec (hfpos j) hnu0 hnu1
    simp only [gpR, gpC, fVec_encD_eq]
    exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩
  have htq2 : ((tQ S K L : ℚ) : ℝ) = (tauQ S K L : ℝ) ^ (2 * S.m + 1) := htq.trans ht
  have H := hK.enc n hn1 (xbR (xbQ S L)) (xbR_posSemidef L) (xbR_diag_le L) (tauQ S K L : ℝ)
    hτ0 hτC (alphaQ S K L : ℝ) hαlo' hαhi' (nuQ S K L : ℝ) (nuQ S K L : ℝ)
    (gR S n (tQ S K L) (sQ S K L) (nuQ S K L))
    (gpR S n (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) K.κ (xbQ S L))
    hnu0'.le hnu8 hnu0' hnu8 (fun j => (hg j).1) (fun j => (hgp j).1)
    (by rw [← htq2, ← hsq]; exact fun j => (hg j).2)
    (by rw [← htq2, ← hsq]; exact fun j => (hgp j).2)
  rw [← htq2, ← hsq] at H
  exact H

/-! ## The output is the pair of triples of Lemma 3.4 -/

/-- Needed to identify the output triples with those of Lemma 3.4. -/
theorem triple_eq {d : ℕ} (T : DOCTriple d) {A B C : Matrix (Fin d) (Fin d) ℝ} (hA : T.A = A)
    (hB : T.B = B) (hC : T.C = C) : (⟨A, B, C⟩ : DOCTriple d) = T := by
  subst hA hB hC; rfl

/-- Needed to identify the output triples with those of Lemma 3.4. -/
theorem toCode_blk {n : ℕ} (x : Idx n S.m) : (toCode S x).2.1 = (blk S x : ℕ) := by
  rcases x with x | x <;> rfl

/-- The first triple of the output is `T1` (step 6 of the map). -/
theorem first_eq (L : List (ℕ × Bool)) :
    (mainInst S K L).first = (T1 S K L : DOCTriple (mainInst S K L).d) := by
  have hA : (T1 S K L).A = (mainInst S K L).A₁.map ((↑) : ℚ → ℝ) := by
    ext u v
    have h := finalOuter_A_eq (S := S) (tQ S K L) (sQ S K L) (nuQ S K L)
      ((idxEquiv _ S.m).symm u) ((idxEquiv _ S.m).symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    simp only [mainInst, Matrix.map_apply, Matrix.of_apply, entA1, decode_eq]
    exact h
  have hB : (T1 S K L).B = (mainInst S K L).B₁.map ((↑) : ℚ → ℝ) := by
    ext u v
    have h := finalOuter_B_eq (S := S) (tQ S K L) (sQ S K L) (nuQ S K L)
      ((idxEquiv _ S.m).symm u) ((idxEquiv _ S.m).symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    simp only [mainInst, Matrix.map_apply, Matrix.of_apply, entB1, decode_eq]
    exact h
  exact triple_eq _ hA hB hB

/-- The second triple of the output is `T2` (step 6 of the map). -/
theorem second_eq (L : List (ℕ × Bool)) :
    (mainInst S K L).second = (T2 S K L : DOCTriple (mainInst S K L).d) := by
  have hA : (T2 S K L).A = (mainInst S K L).A₂.map ((↑) : ℚ → ℝ) := by
    ext u v
    have h := finalInner_A_eq (S := S) (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) K.κ
      (xbQ S L) ((idxEquiv _ S.m).symm u) ((idxEquiv _ S.m).symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    simp only [mainInst, Matrix.map_apply, Matrix.of_apply, entA2, decode_eq, toCode_blk]
    exact h
  have hB : (T2 S K L).B = (mainInst S K L).B₂.map ((↑) : ℚ → ℝ) := by
    ext u v
    have h := finalInner_B_eq (S := S) (tQ S K L) (sQ S K L) (nuQ S K L) (alphaQ S K L) K.κ
      (xbQ S L) ((idxEquiv _ S.m).symm u) ((idxEquiv _ S.m).symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    simp only [mainInst, Matrix.map_apply, Matrix.of_apply, entB2, decode_eq, toCode_blk]
    exact h
  exact triple_eq _ hA hB hB

/-! ## Promise, YES and NO -/

/-- Section 5 of the written proof: properties in all cases (the promise), YES (TCP width at most
`k`) and NO (TCP width greater than `(1 + 1/256) k`), for a list with at least one clause. -/
theorem mainInst_props (L : List (ℕ × Bool)) (h3 : L.length % 3 = 0) (hM : 1 ≤ L.length / 3)
    {C₆ : ℝ} (hK : Good S K C₆) :
    DOCPairInstance.Promise S.m (mainInst S K L) ∧
      (LitSatisfiable L →
        tcpWidth ((mainInst S K L).first.comp (mainInst S K L).second) ≤ (mainInst S K L).k) ∧
      (LitNo L → (1 + 1 / 256 : ℝ≥0∞) * (mainInst S K L).k <
        tcpWidth ((mainInst S K L).first.comp (mainInst S K L).second)) := by
  obtain ⟨hD1, hD2, -, -, hC1, hC2, hP1, hP2, hEB, -, -, hfwB, hfwC, -, hup, hlow⟩ :=
    encodingProps_T L hK
  have e1 := first_eq (S := S) (K := K) L
  have e2 := second_eq (S := S) (K := K) L
  have hcomp : (mainInst S K L).first.comp (mainInst S K L).second =
      ((T1 S K L).comp (T2 S K L) : DOCTriple (mainInst S K L).d) := by rw [e1, e2]
  have hmk : S.m ≤ 12 * mOf S L + 1 := by have := m_le_mOf (S := S) L h3 hM; omega
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · unfold DOCPairInstance.Promise
    rw [e1, e2]
    exact ⟨hD1, hD2, hC1, hC2, hP1, hP2, by rw [← docMap_comp_eq]; exact hEB, hfwB, hfwC, hmk⟩
  · have hsat := litSatisfiable_copies L (vBound L) S.m h3 (lt_vBound L) h
    have hY := yMat_yes (copies S L) (copies_mod L h3) hsat
    have hX : xbR (xbQ S L) ∈ FW (nOf S L) (12 * mOf S L + 1) := by
      rw [xbR_eq]
      exact GFW_smul_mem hY (by unfold yOf; positivity)
    have := hup (12 * mOf S L + 1) (by have := m_le_mOf (S := S) L h3 hM; have := S.three_le; omega)
      hX
    rw [max_eq_left hmk] at this
    rw [hcomp, tcpWidth_le_iff]
    exact this
  · have hno := litNo_copies L (vBound L) S.m h3 (lt_vBound L) (by have := S.three_le; omega) h
    apply gap_of_not_inTCP
    intro hK'
    rw [hcomp] at hK'
    have hk : (mainInst S K L).k = 12 * mOf S L + 1 := rfl
    obtain ⟨Xh, hXh, hclose⟩ := hlow _ (by rw [hk]; omega) hK'
    have hy0 : (0 : ℝ) < yOf S L := by unfold yOf; positivity
    have hZ : (yOf S L : ℝ) • Xh ∈ FW (nOf S L) ((mainInst S K L).k + (mainInst S K L).k / 256) :=
      GFW_smul_mem hXh hy0.le
    obtain ⟨x, y, hxy⟩ := yMat_no (copies S L) (copies_mod L h3) hno _ hZ
    have hN : ((25 * ((copies S L).length / 3) + 1 : ℕ) : ℝ) = (nOf S L : ℝ) := rfl
    rw [hN] at hxy
    have hYe : ((yMat (copies S L) x y : ℚ) : ℝ) = (yOf S L : ℝ) * xbR (xbQ S L) x y := by
      have := congrFun (congrFun (xbR_eq (S := S) L) x) y
      rw [this]
      simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      field_simp
    have hd : |((yOf S L : ℝ) • Xh) x y - ((yMat (copies S L) x y : ℚ) : ℝ)| =
        (yOf S L : ℝ) * |Xh x y - xbR (xbQ S L) x y| := by
      rw [Matrix.smul_apply, hYe, smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hy0]
    rw [hd] at hxy
    have hc := hclose x y
    have hC13 : (1 : ℝ) ≤ K.C₁₃ := by exact_mod_cast hK.C₁₃_pos
    have hn0 : (0 : ℝ) < nOf S L := by unfold nOf; positivity
    have htau : (tauQ S K L : ℝ) = 1 / ((K.C₁₃ : ℝ) * ((81 * (nOf S L : ℝ) ^ 2 + 1) *
        (yOf S L : ℝ) * (nOf S L : ℝ) ^ 4 * ((K.C₆ : ℝ) + 1))) := by
      simp [tauQ, bigT]
    have key : (81 * (nOf S L : ℝ) ^ 2 + 1) * ((yOf S L : ℝ) *
        (C₆ * (nOf S L : ℝ) ^ 4 * (tauQ S K L : ℝ))) = C₆ / (K.C₁₃ * ((K.C₆ : ℝ) + 1)) := by
      rw [htau]; field_simp
    have hlt : C₆ / (K.C₁₃ * ((K.C₆ : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]
      have := hK.C₆_le
      have : (0 : ℝ) ≤ K.C₆ := by positivity
      nlinarith
    have hQ : (0 : ℝ) ≤ 81 * (nOf S L : ℝ) ^ 2 + 1 := by positivity
    have : (81 * (nOf S L : ℝ) ^ 2 + 1) * ((yOf S L : ℝ) * |Xh x y - xbR (xbQ S L) x y|) ≤
        (81 * (nOf S L : ℝ) ^ 2 + 1) * ((yOf S L : ℝ) *
          (C₆ * (nOf S L : ℝ) ^ 4 * (tauQ S K L : ℝ))) := by gcongr
    linarith

end FactorWidthTwoPptChannelCompositions.Channel
