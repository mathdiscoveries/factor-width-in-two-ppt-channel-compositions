/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Approx.Sound
public import FactorWidthTwoPptChannelCompositions.Approx.Search
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Positivity

/-! # Both bounds for the values of the grid search

Let `S` be a seed and `V_δ + α I = ∑ s, z_s z_sᵀ` with `r` real vectors `z_s` of admissible
supports, all entries in `[-B, B]`, and let `P s u` say `z_s u ≠ 0`. With `Vq` the rational
matrix of `V_δ` (`seedVq`):

* every candidate `c` of the grid of step `1 / N` with pattern `P` has `α ≤ certVal c`
  (`alpha_le_certVal`);
* for `N ≥ 1` some candidate (the vectors `z_s` rounded down to the grid) has value at most
  `α + (m + 1) r (2 B + 1) / N` (`exists_cand_certVal_le`). -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions
namespace Approx

open Matrix

/-- The rational matrix `V_δ` of Section 2.6 of the written proof: diagonal entries
`∑ z, |E z u|`, entry `(u, v)` with `u ≠ v` equal to `2 (1 - δ) E u v`. -/
def seedVq {m : ℕ} (E : Matrix (Fin m) (Fin m) ℚ) (δ : ℚ) (u v : Fin m) : ℚ :=
  if u = v then ∑ z, |E z u| else 2 * (1 - δ) * E u v

/-- Section 2.6 of the written proof; needed because the search computes with rationals. -/
theorem seedVq_cast {m : ℕ} (E : Matrix (Fin m) (Fin m) ℚ) (δ : ℚ) (u v : Fin m) :
    (seedVq E δ u v : ℝ) = seedV E δ u v := by
  unfold seedVq seedV
  rw [Matrix.of_apply]
  split_ifs <;> push_cast <;> rfl

/-- Needed to compare the rational residues of the search with real matrices. -/
theorem resid_cast {r m : ℕ} (E : Matrix (Fin m) (Fin m) ℚ) (δ : ℚ) (N : ℕ) (c : List ℤ)
    (u v : Fin m) : (resid (r := r) (seedVq E δ) N c u v : ℝ) =
      seedV E δ u v - ∑ s : Fin r, (entry N c s u : ℝ) * (entry N c s v : ℝ) := by
  simp only [resid, Rat.cast_sub, Rat.cast_sum, Rat.cast_mul, seedVq_cast]

/-- Needed to read the entries of the rounded candidate. -/
theorem getD_ofFn {n : ℕ} (g : Fin n → ℤ) (i : Fin n) : (List.ofFn g).getD i 0 = g i := by
  simp [List.getD_eq_getElem?_getD]

/-- Soundness of the search in step 3 of the map of Theorem C (replaced). -/
theorem alpha_le_certVal (S : Seed) {r : ℕ} (z : Fin r → Fin S.m → ℝ) (B N : ℕ)
    (hz : ∀ s, Admissible S.h {u | z s u ≠ 0}) {c : List ℤ}
    (hc : c ∈ cands (fun s u => decide (z s u ≠ 0)) B N) :
    S.α ≤ (certVal r (seedVq S.E S.δ) N c : ℝ) := by
  set a : ℝ := (certVal r (seedVq S.E S.δ) N c : ℝ)
  set w : Fin r → Fin S.m → ℝ := fun s u => (entry N c s u : ℝ) with hw
  have hsupp : ∀ s, Admissible S.h {u | w s u ≠ 0} := by
    intro s
    refine admissible_mono (hz s) fun u hu => ?_
    simp only [Set.mem_ofPred_eq] at hu ⊢
    intro hzu
    apply hu
    have hmem := getD_mem_of_mem_sectionsFn hc (finProdFinEquiv (s, u))
    simp only [opts, Equiv.symm_apply_apply, hzu, ne_eq, not_true_eq_false, decide_false,
      Bool.false_eq_true, ite_false, List.mem_singleton] at hmem
    simp only [hw, entry, hmem, Int.cast_zero, zero_div, Rat.cast_zero]
  refine alpha_le_of_cert S w hsupp a
    (fun u v => seedV S.E S.δ u v + (if u = v then a else 0) - ∑ s, w s u * w s v)
    (fun u v => rfl) fun u => ?_
  have hle := le_finMax (fun u => (∑ v, |if v = u then 0 else resid (r := r)
    (seedVq S.E S.δ) N c u v|) - resid (r := r) (seedVq S.E S.δ) N c u u) u
  have hcast := (Rat.cast_le (K := ℝ)).2 hle
  have hterm : ∀ v, |if v = u then (0 : ℝ) else seedV S.E S.δ u v + (if u = v then a else 0) -
      ∑ s, w s u * w s v| = ((|if v = u then 0 else resid (r := r) (seedVq S.E S.δ) N c u v| :
        ℚ) : ℝ) := by
    intro v
    by_cases h : v = u
    · simp [h]
    · simp only [h, ite_false, Ne.symm h, add_zero, Rat.cast_abs, resid_cast, hw]
  simp only [hterm, ite_true]
  rw [← Rat.cast_sum]
  have := resid_cast (r := r) S.E S.δ N c u u
  simp only [Rat.cast_sub] at hcast
  rw [this] at hcast
  simp only [hw]
  change _ ≤ a at hcast
  linarith

/-- The rounding error of a product, for the completeness of the search. -/
theorem abs_mul_sub_mul_le {x y x' y' B e : ℝ} (hx : |x| ≤ B) (hy' : |y'| ≤ B + 1)
    (hdx : |x - x'| ≤ e) (hdy : |y - y'| ≤ e) : |x * y - x' * y'| ≤ (2 * B + 1) * e := by
  have h1 : x * y - x' * y' = x * (y - y') + y' * (x - x') := by ring
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  have he : 0 ≤ e := (abs_nonneg _).trans hdx
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h2 : |x| * |y - y'| ≤ B * e := mul_le_mul hx hdy (abs_nonneg _) hB
  have h3 : |y'| * |x - x'| ≤ (B + 1) * e := mul_le_mul hy' hdx (abs_nonneg _) (by linarith)
  linarith

/-- Completeness of the search in step 3 of the map of Theorem C (replaced), by rounding the
vectors of a decomposition of `Q` down to the grid. -/
theorem exists_cand_certVal_le (S : Seed) {r : ℕ} (z : Fin r → Fin S.m → ℝ) (B N : ℕ)
    (hN : 1 ≤ N) (hB : ∀ s u, |z s u| ≤ B)
    (hQ : ∀ u v, seedV S.E S.δ u v + (if u = v then S.α else 0) = ∑ s, z s u * z s v) :
    ∃ c ∈ cands (fun s u => decide (z s u ≠ 0)) B N,
      (certVal r (seedVq S.E S.δ) N c : ℝ) ≤ S.α + (S.m + 1) * (r * (2 * B + 1)) / N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set k : Fin r → Fin S.m → ℤ := fun s u => ⌊z s u * N⌋ with hk
  set g : Fin (r * S.m) → ℤ := fun i => k (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  refine ⟨List.ofFn g, ofFn_mem_sectionsFn g fun i => ?_, ?_⟩
  · unfold opts
    split_ifs with h
    · have hz := hB (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      rw [abs_le] at hz
      apply mem_intsUpTo
      · refine Int.le_floor.2 ?_
        push_cast
        nlinarith
      · have := Int.floor_le (z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 * N)
        have h2 : ((k (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℤ) : ℝ) ≤
            ((B * N : ℕ) : ℝ) := by push_cast; nlinarith
        exact_mod_cast h2
    · simp only [decide_eq_true_eq, not_not] at h
      show ⌊z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 * N⌋ ∈ [0]
      rw [h, zero_mul, Int.floor_zero]
      exact List.mem_singleton_self 0
  -- the entries of the rounded candidate
  have hentry : ∀ s u, (entry N (List.ofFn g) s u : ℝ) = (k s u : ℝ) / N := by
    intro s u
    simp only [entry, getD_ofFn, g, Equiv.symm_apply_apply, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_natCast]
  set C : ℝ := (r * (2 * B + 1) : ℝ)
  -- rounding errors of single entries
  have hdiff : ∀ s u, |z s u - (k s u : ℝ) / N| ≤ 1 / N := by
    intro s u
    have h1 : (k s u : ℝ) ≤ z s u * N := Int.floor_le _
    have h2 : z s u * N < (k s u : ℝ) + 1 := Int.lt_floor_add_one _
    have e : z s u - (k s u : ℝ) / N = (z s u * N - k s u) / N := by
      rw [sub_div, mul_div_cancel_right₀ _ hNpos.ne']
    rw [e, abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos, abs_le]
    constructor <;> linarith
  have hround : ∀ s u, |(k s u : ℝ) / N| ≤ B + 1 := by
    intro s u
    have h1 := hdiff s u
    have h2 := hB s u
    have h3 : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]; exact_mod_cast hN
    have := abs_sub_abs_le_abs_sub ((k s u : ℝ) / N) (z s u)
    rw [abs_sub_comm] at this
    linarith
  have herr : ∀ u v, |seedV S.E S.δ u v - ∑ s, (k s u : ℝ) / N * ((k s v : ℝ) / N) +
      (if u = v then S.α else 0)| ≤ C / N := by
    intro u v
    have : seedV S.E S.δ u v - ∑ s, (k s u : ℝ) / N * ((k s v : ℝ) / N) +
        (if u = v then S.α else 0) =
          ∑ s, (z s u * z s v - (k s u : ℝ) / N * ((k s v : ℝ) / N)) := by
      rw [Finset.sum_sub_distrib, ← hQ]; ring
    rw [this]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hs : ∀ s ∈ (Finset.univ : Finset (Fin r)),
        |z s u * z s v - (k s u : ℝ) / N * ((k s v : ℝ) / N)| ≤ (2 * B + 1) * (1 / N) :=
      fun s _ => abs_mul_sub_mul_le (hB s u) (hround s v) (hdiff s u) (hdiff s v)
    refine (Finset.sum_le_sum hs).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]
    ring
  have hC : 0 ≤ C / N := by positivity
  refine finMax_cast_le _ (by have := S.α_pos; positivity) fun u => ?_
  have hres : ∀ v, (resid (r := r) (seedVq S.E S.δ) N (List.ofFn g) u v : ℝ) =
      seedV S.E S.δ u v - ∑ s, (k s u : ℝ) / N * ((k s v : ℝ) / N) := by
    intro v
    rw [resid_cast]
    simp only [hentry]
  have hsum : (((∑ v, |if v = u then 0 else resid (r := r) (seedVq S.E S.δ) N (List.ofFn g)
      u v|) : ℚ) : ℝ) ≤ S.m * (C / N) := by
    rw [Rat.cast_sum]
    have : ∀ v ∈ (Finset.univ : Finset (Fin S.m)), ((|if v = u then 0 else
        resid (r := r) (seedVq S.E S.δ) N (List.ofFn g) u v| : ℚ) : ℝ) ≤ C / N := by
      intro v _
      by_cases h : v = u
      · simp [h, hC]
      · simp only [h, ite_false, Rat.cast_abs, hres]
        have := herr u v
        rwa [ite_eq_right (Ne.symm h), add_zero] at this
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp
  have hdiag := herr u u
  rw [ite_eq_left rfl, abs_le] at hdiag
  rw [Rat.cast_sub, hres u]
  have e1 : ((S.m : ℝ) + 1) * C / N = S.m * (C / N) + C / N := by ring
  rw [e1]
  linarith [hsum, hdiag.1]

end Approx
end FactorWidthTwoPptChannelCompositions
