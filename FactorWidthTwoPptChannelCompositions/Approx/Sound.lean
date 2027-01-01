/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Seed.Data
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Certified upper bounds for `α`

For a seed `S`, let `w_s` (`s < r`) be real vectors with admissible supports and `a` a real
number such that `D = V_δ + a I - ∑ s, w_s w_sᵀ` is diagonally dominant with nonnegative diagonal
in the form `∑_{v ≠ u} |D u v| ≤ D u u` for every `u`. Then `α ≤ a` (`alpha_le_of_cert`). The
proof pairs `D` and the `w_s w_sᵀ` with the supporting functional `W`: `Tr(W w wᵀ) ≥ 0` by (W1),
`Tr(W D) ≥ 0` because pairs of indices are admissible and `W` has nonnegative diagonal, and
`Tr(W (V_δ + a I)) = (a - α) Tr W` by (W2), with `Tr W ≥ W p p = 1` by (W3). This replaces the
use of Tarski–Seidenberg in step 3 of the map of Theorem C (Section 5 of the written proof). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Approx

open Matrix

/-- Section 2.7 of the written proof; used for the supports of the rounded vectors and of vectors
supported on pairs. -/
theorem admissible_mono {m : ℕ} {h : Fin m → Fin m → ℤ} {A B : Set (Fin m)}
    (hB : Admissible h B) (hAB : A ⊆ B) : Admissible h A := by
  obtain ⟨q, hq⟩ := hB
  exact ⟨q, fun u hu v hv huv => hq u (hAB hu) v (hAB hv) huv⟩

/-- The fact on pairs in the proof of Lemma 2.8 of the written proof; needed for the diagonally
dominant part of a certificate. -/
theorem admissible_pair (S : Seed) (u v : Fin S.m) : Admissible S.h {u, v} := by
  have hE : ∀ x, S.E x x ≠ 0 := fun x hx => by
    have := S.E_posDef.diag_pos (i := x)
    simp [hx] at this
  have h1 := S.h_le u v v (hE v)
  have h2 := S.h_le v u u (hE u)
  have h3 := S.a_anti u v
  refine ⟨fun x => if x = u then S.h u v else 0, ?_⟩
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · simp [Ne.symm hxy]
  · simp [hxy]; omega
  · exact absurd rfl hxy

/-- Needed to apply (W1), which is stated for complex vectors, to real vectors. -/
theorem re_quad_ofReal {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    (star (fun i => (x i : ℂ)) ⬝ᵥ (W.map ((↑) : ℝ → ℂ)) *ᵥ (fun i => (x i : ℂ))).re =
      ∑ i, ∑ j, x i * W i j * x j := by
  simp only [dotProduct, mulVec, Pi.star_apply, Complex.star_def, Complex.conj_ofReal,
    Matrix.map_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- (W1) of Lemma 2.8 of the written proof, for real vectors. -/
theorem quad_nonneg (S : Seed) (x : Fin S.m → ℝ) (hx : Admissible S.h {u | x u ≠ 0}) :
    0 ≤ ∑ i, ∑ j, x i * S.W i j * x j := by
  rw [← re_quad_ofReal]
  refine S.W1 _ ?_
  simpa using hx

/-- The step on `2 × 2` principal submatrices in the proof of Lemma 2.8 of the written proof;
needed for the diagonally dominant part of a certificate. -/
theorem two_abs_W_le (S : Seed) (u v : Fin S.m) :
    2 * |S.W u v| ≤ S.W u u + S.W v v := by
  have key : ∀ c : ℝ, 0 ≤ S.W u u + 2 * c * S.W u v + c ^ 2 * S.W v v := by
    intro c
    have h := quad_nonneg S (fun i => (if i = u then 1 else 0) + c * (if i = v then 1 else 0))
      (admissible_mono (admissible_pair S u v) fun i hi => by
        by_contra hne
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
        simp [hne.1, hne.2] at hi)
    simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [S.W_symm u v] at h
    nlinarith [h]
  have h1 := key 1
  have h2 := key (-1)
  rcases abs_cases (S.W u v) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith

/-- The pairing of `W` with the diagonally dominant part of a certificate, for the lower bound in
step 3 of the map of Theorem C (replaced). -/
theorem sum_W_mul_nonneg (S : Seed) (D : Fin S.m → Fin S.m → ℝ) (hDs : ∀ u v, D v u = D u v)
    (hdd : ∀ u, ∑ v, |if v = u then 0 else D u v| ≤ D u u) :
    0 ≤ ∑ u, ∑ v, S.W u v * D u v := by
  set O : Fin S.m → Fin S.m → ℝ := fun u v => |if v = u then 0 else D u v| with hO
  have hOs : ∀ u v, O v u = O u v := by
    intro u v
    simp only [hO]
    by_cases h : u = v
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), hDs]
  have hpt : ∀ u v, -((S.W u u + S.W v v) / 2 * O u v) + (if v = u then S.W u u * D u u else 0)
      ≤ S.W u v * D u v := by
    intro u v
    by_cases h : v = u
    · subst h; simp [hO]
    · simp only [hO, ite_eq_right h, add_zero]
      have h1 := two_abs_W_le S u v
      have h2 : |S.W u v * D u v| = |S.W u v| * |D u v| := abs_mul _ _
      have h3 := neg_abs_le (S.W u v * D u v)
      have h4 : 0 ≤ |D u v| := abs_nonneg _
      nlinarith
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpt u v
  have hswap : ∑ u, ∑ v, (S.W u u + S.W v v) / 2 * O u v = ∑ u, S.W u u * ∑ v, O u v := by
    have : ∑ u, ∑ v, S.W v v * O u v = ∑ u, ∑ v, S.W u u * O u v := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hOs]
    have hr : ∑ u, S.W u u * ∑ v, O u v = ∑ u, ∑ v, S.W u u * O u v := by
      simp only [Finset.mul_sum]
    calc ∑ u, ∑ v, (S.W u u + S.W v v) / 2 * O u v
        = (1 / 2) * (∑ u, ∑ v, S.W u u * O u v) + (1 / 2) * (∑ u, ∑ v, S.W v v * O u v) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ u, S.W u u * ∑ v, O u v := by rw [this, hr]; ring
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at hsum
  rw [hswap] at hsum
  have hfin : 0 ≤ ∑ u, S.W u u * (D u u - ∑ v, O u v) :=
    Finset.sum_nonneg fun u _ => mul_nonneg (S.W3.2 u) (by linarith [hdd u])
  simp only [mul_sub, Finset.sum_sub_distrib] at hfin
  linarith

/-- Section 2.6 of the written proof; needed to read (W2) entry by entry. -/
theorem seedV_symm (S : Seed) (u v : Fin S.m) : seedV S.E S.δ v u = seedV S.E S.δ u v := by
  unfold seedV
  by_cases h : u = v
  · subst h; rfl
  · simp [h, Ne.symm h, S.E_symm]

/-- Replaces the minimality of `α` (Lemma 2.8 of the written proof) and Tarski–Seidenberg in
step 3 of the map of Theorem C: the lower bound for the values of the search. -/
theorem alpha_le_of_cert (S : Seed) {r : ℕ} (w : Fin r → Fin S.m → ℝ)
    (hw : ∀ s, Admissible S.h {u | w s u ≠ 0}) (a : ℝ) (D : Fin S.m → Fin S.m → ℝ)
    (hD : ∀ u v, D u v = seedV S.E S.δ u v + (if u = v then a else 0) - ∑ s, w s u * w s v)
    (hdd : ∀ u, ∑ v, |if v = u then 0 else D u v| ≤ D u u) : S.α ≤ a := by
  have hDs : ∀ u v, D v u = D u v := by
    intro u v
    rw [hD, hD, seedV_symm]
    simp only [eq_comm (a := v), mul_comm (w _ v)]
  have h1 := sum_W_mul_nonneg S D hDs hdd
  have h2 : 0 ≤ ∑ s, ∑ u, ∑ v, w s u * S.W u v * w s v :=
    Finset.sum_nonneg fun s _ => quad_nonneg S (w s) (hw s)
  have hW2 : ∑ u, ∑ v, S.W u v * (seedV S.E S.δ u v + if u = v then S.α else 0) = 0 := by
    have := S.W2
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    refine Eq.trans ?_ this
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : u = v
    · subst h; rfl
    · rw [seedV_symm S u v, ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hsplit : ∀ c : ℝ, ∑ u, ∑ v, S.W u v * (seedV S.E S.δ u v + if u = v then c else 0) =
      ∑ u, ∑ v, S.W u v * seedV S.E S.δ u v + c * ∑ u, S.W u u := by
    intro c
    simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _
  have hexp : ∑ u, ∑ v, S.W u v * (seedV S.E S.δ u v + if u = v then a else 0) =
      ∑ u, ∑ v, S.W u v * D u v + ∑ s, ∑ u, ∑ v, w s u * S.W u v * w s v := by
    have : ∀ u v, S.W u v * (seedV S.E S.δ u v + if u = v then a else 0) =
        S.W u v * D u v + ∑ s, w s u * S.W u v * w s v := by
      intro u v
      rw [hD, Finset.sum_congr rfl fun s _ => (by ring : w s u * S.W u v * w s v =
        S.W u v * (w s u * w s v)), ← Finset.mul_sum]
      ring
    simp only [this, Finset.sum_add_distrib]
    congr 1
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have htr : 1 ≤ ∑ u, S.W u u := by
    rw [← S.W3.1]
    exact Finset.single_le_sum (fun u _ => S.W3.2 u) (Finset.mem_univ S.p)
  rw [hsplit] at hW2 hexp
  have : 0 ≤ (a - S.α) * ∑ u, S.W u u := by nlinarith
  by_contra hlt
  push Not at hlt
  nlinarith

end Approx
end FactorWidthTwoPptChannelCompositions
