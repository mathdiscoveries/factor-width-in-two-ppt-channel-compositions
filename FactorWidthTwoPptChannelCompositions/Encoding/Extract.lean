/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Encoding.Defs
public import FactorWidthTwoPptChannelCompositions.Cones
public import FactorWidthTwoPptChannelCompositions.Extract.Gram

/-! # The extraction

Lemma 3.3 of the written proof (robust extraction), in a form whose hypotheses are bounds as in (3)
on the populations of the atoms and that the sum of their first coherences is within `t²` of the
main block of `V̂` in every entry. The bound (2) for the cropped atoms is derived from this in the
proof. The number of atoms is at most `5 (2mn)² + 1`, in place of the `3 (2mn)²` of the written
proof (see `GInTCP.exists_few`). The claims about admissible supports
use integer potentials obtained by rounding real ones (in place of Lemma 1.6). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions

open Matrix

/-- The main block `V_main = I_n ⊗ Q' + γ X̄ ⊗ e_p e_pᵀ` of `V̂` (Lemma 3.1(b)), with
`Q' = V_δ + α' I`. -/
noncomputable def vMain (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (α' γ : ℝ) :
    Matrix (Fin n × Fin S.m) (Fin n × Fin S.m) ℝ :=
  Matrix.of fun x y =>
    (if x.1 = y.1 then (seedV S.E S.δ + α' • (1 : Matrix (Fin S.m) (Fin S.m) ℝ)) x.2 y.2 else 0) +
      (if x.2 = S.p ∧ y.2 = S.p then γ * Xb x.1 y.1 else 0)

namespace Extract

/-- The diagonal entries of `V_main` (Lemma 3.1(b)(ii)), used for the size of entries in the
proof of Lemma 3.3. -/
theorem vMain_self (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (α' γ : ℝ) (a : Fin n)
    (i : Fin S.m) :
    vMain S n Xb α' γ (a, i) (a, i) =
      seedV S.E S.δ i i + α' + (if i = S.p then γ * Xb a a else 0) := by
  simp [vMain, and_self]

/-- The entry `(p, p)` of `W V_ab W` for the block `V_ab`, `a ≠ b`, of `V_main`, by (W3). It is the
value that the off-diagonal Gram entries `G_ab` approximate in the proof of Lemma 3.3 ("The Gram
matrix"). -/
theorem sum_W_vMain_off (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (α' γ : ℝ)
    {a b : Fin n} (hab : a ≠ b) :
    ∑ i, ∑ j, S.W S.p i * S.W S.p j * vMain S n Xb α' γ (a, i) (b, j) = γ * Xb a b := by
  simp [vMain, hab, ite_and, S.W3.1]

/-- The trace of `W V_aa` for the diagonal block `V_aa` of `V_main`, by (W2) and (W3). It enters the
upper bound for the diagonal Gram entries `G_aa` in the proof of Lemma 3.3 ("The Gram matrix"). -/
theorem sum_W_vMain_diag (S : Seed) (n : ℕ) (Xb : Matrix (Fin n) (Fin n) ℝ) (α' γ : ℝ)
    (a : Fin n) :
    ∑ i, ∑ j, S.W i j * vMain S n Xb α' γ (a, j) (a, i) =
      (α' - S.α) * ∑ i, S.W i i + γ * Xb a a := by
  set Q := seedV S.E S.δ + S.α • (1 : Matrix (Fin S.m) (Fin S.m) ℝ) with hQ
  have h0 : ∑ i, ∑ j, S.W i j * Q j i = 0 := by
    have := S.W2
    simpa [Matrix.trace, Matrix.mul_apply, hQ] using this
  have h1 : ∑ i, ∑ j, S.W i j * (1 : Matrix (Fin S.m) (Fin S.m) ℝ) j i = ∑ i, S.W i i := by
    simp [Matrix.one_apply]
  have h2 : ∑ i, ∑ j, S.W i j * (if j = S.p ∧ i = S.p then γ * Xb a a else 0) = γ * Xb a a := by
    simp [ite_and, S.W3.1]
  calc ∑ i, ∑ j, S.W i j * vMain S n Xb α' γ (a, j) (a, i)
      = ∑ i, ∑ j, (S.W i j * Q j i + (α' - S.α) * (S.W i j *
          (1 : Matrix (Fin S.m) (Fin S.m) ℝ) j i) +
          S.W i j * (if j = S.p ∧ i = S.p then γ * Xb a a else 0)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [vMain, Matrix.of_apply, ↓reduceIte, hQ, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        ring
    _ = ∑ i, ∑ j, S.W i j * Q j i +
          (α' - S.α) * ∑ i, ∑ j, S.W i j * (1 : Matrix (Fin S.m) (Fin S.m) ℝ) j i +
          ∑ i, ∑ j, S.W i j * (if j = S.p ∧ i = S.p then γ * Xb a a else 0) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (α' - S.α) * ∑ i, S.W i i + γ * Xb a a := by rw [h0, h1, h2, zero_add]

/-- Passes from the summed population bounds (3) to the bounds (1) for one atom in the proof of
Lemma 3.3. -/
theorem term_le_of_sum {r : ℕ} (f : Fin r → ℝ) (hf : ∀ s, 0 ≤ f s) {B : ℝ}
    (h : ∑ s, f s ≤ B) (s : Fin r) : f s ≤ B :=
  (Finset.single_le_sum (fun s _ => hf s) (Finset.mem_univ s)).trans h

/-- The last computation in the proof of Lemma 3.3 ("Conclusion"), with the constants of this
formalization. -/
theorem final_arith (CW C₁ τ t α α' c₀ n : ℝ) (hCW1 : 1 ≤ CW) (hC₁ : 0 ≤ C₁) (hτ : 0 < τ)
    (hn : 1 ≤ n) (hc₀ : 0 < c₀) (hα' : α' ≤ α + t ^ 2) (ht2 : t ^ 2 ≤ τ) :
    (CW ^ 2 * (C₁ * n ^ 2 * τ) + (α' - α) * CW) / (2 * (c₀ / n) ^ 2) ≤
      CW ^ 2 * (C₁ + 1) * n ^ 4 * τ / c₀ ^ 2 := by
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn
  have hCW2 : CW ≤ CW ^ 2 := by nlinarith
  have h1 : (α' - α) * CW ≤ τ * CW :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h2 : τ * CW ≤ CW ^ 2 * n ^ 2 * τ := by
    have : CW ≤ CW ^ 2 * n ^ 2 := hCW2.trans (le_mul_of_one_le_right (by positivity) hn2)
    nlinarith
  have hnum : CW ^ 2 * (C₁ * n ^ 2 * τ) + (α' - α) * CW ≤ CW ^ 2 * (C₁ + 1) * n ^ 2 * τ := by
    nlinarith
  have hn0 : 0 < n := by linarith
  have hγ0 : 0 < 2 * (c₀ / n) ^ 2 := by positivity
  rw [div_le_div_iff₀ hγ0 (by positivity)]
  have hγe : CW ^ 2 * (C₁ + 1) * n ^ 4 * τ * (2 * (c₀ / n) ^ 2) =
      2 * (CW ^ 2 * (C₁ + 1) * n ^ 2 * τ) * c₀ ^ 2 := by
    field_simp
  rw [hγe]
  have hK : 0 ≤ CW ^ 2 * (C₁ + 1) * n ^ 2 * τ := by positivity
  have hc2 : 0 < c₀ ^ 2 := by positivity
  nlinarith

end Extract

/-- Lemma 3.3 of the written proof. Here `t = τ ^ (2 m + 1)`, `s = c₀ / n` and `γ = 2 s²`. -/
theorem extraction (S : Seed) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ τ₀ C₅ : ℝ, 0 < τ₀ ∧ 0 ≤ C₅ ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (Xb : Matrix (Fin n) (Fin n) ℝ), Xb.PosSemidef → (∀ a, Xb a a ≤ 1) →
    ∀ (c₀ : ℝ), 0 < c₀ → c₀ ≤ 1 / 2 → ∀ (k : ℕ), 1 ≤ k → ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    ∀ α' : ℝ, S.α ≤ α' → α' ≤ S.α + (τ ^ (2 * S.m + 1)) ^ 2 →
    ∀ (r : ℕ) (x y : Fin r → Idx n S.m → ℂ), r ≤ 5 * Fintype.card (Idx n S.m) ^ 2 + 1 →
    (∀ s, (Finset.univ.filter fun i => x s i ≠ 0 ∨ y s i ≠ 0).card ≤ k) →
    (∀ a i j, i ≠ j → ∑ s, ‖x s (.inl (a, i))‖ ^ 2 * ‖y s (.inl (a, j))‖ ^ 2 ≤
      C₀ * (τ ^ (2 * S.m + 1)) ^ S.h i j) →
    (∀ a b i, a ≠ b → i ≠ S.p → ∑ s, ‖x s (.inl (a, i))‖ ^ 2 * ‖y s (.inl (b, S.p))‖ ^ 2 ≤
      C₀ * (τ ^ (2 * S.m + 1)) ^ S.h i S.p) →
    (∀ a b j, a ≠ b → j ≠ S.p → ∑ s, ‖x s (.inl (b, S.p))‖ ^ 2 * ‖y s (.inl (a, j))‖ ^ 2 ≤
      C₀ * (τ ^ (2 * S.m + 1)) ^ S.h S.p j) →
    (∀ a b i j, a ≠ b → i ≠ S.p → j ≠ S.p →
      ∑ s, ‖x s (.inl (a, i))‖ ^ 2 * ‖y s (.inl (b, j))‖ ^ 2 ≤ (τ ^ (2 * S.m + 1)) ^ 2) →
    (∀ u v, ‖∑ s, x s (.inl u) * y s (.inl u) * star (x s (.inl v) * y s (.inl v)) -
      ((vMain S n Xb α' (2 * (c₀ / n) ^ 2) u v : ℝ) : ℂ)‖ ≤ (τ ^ (2 * S.m + 1)) ^ 2) →
    ∃ Xh ∈ FW n k, ∀ a b, |Xh a b - Xb a b| ≤ C₅ * n ^ 4 * τ / c₀ ^ 2 := by
  classical
  have hm1 : 1 ≤ S.m := by have := S.three_le; omega
  have hC0m : 1 ≤ C₀ ^ S.m := one_le_pow₀ hC₀
  have hα := S.α_pos
  set Cz : ℝ := (∑ i, |seedV S.E S.δ i i|) + S.α + 4 with hCz
  have hseed0 : 0 ≤ ∑ i, |seedV S.E S.δ i i| := by positivity
  have hCz0 : 0 ≤ Cz := by rw [hCz]; linarith
  set C₁ : ℝ := 42 * (S.m : ℝ) ^ 2 * Cz + 1 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set CW := Extract.wNorm S with hCWd
  have hCW1 : 1 ≤ CW := Extract.one_le_wNorm S
  refine ⟨1 / (2 * C₀ ^ S.m), CW ^ 2 * (C₁ + 1), by positivity, by positivity, ?_⟩
  intro n hn Xb _ hXb1 c₀ hc₀ hc₀2 k hk τ hτ hττ₀ α' hα'1 hα'2 r x y hr hwidth h3a h3b h3c
    h3d h2
  set t := τ ^ (2 * S.m + 1) with ht
  set γ : ℝ := 2 * (c₀ / n) ^ 2 with hγ
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCτ : C₀ ^ S.m * τ < 1 := by
    rw [le_div_iff₀ (by positivity)] at hττ₀
    nlinarith
  have hτ1 : τ < 1 := by nlinarith
  have ht0 : 0 < t := by positivity
  have htτ : t ≤ τ := pow_le_of_le_one hτ.le hτ1.le (by omega)
  have ht2 : t ^ 2 ≤ τ := by nlinarith
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ ≤ 1 / 2 := by
    have h1 : c₀ / n ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h2 : 0 ≤ c₀ / n := by positivity
    rw [hγ]; nlinarith
  -- size of entries
  have hsize : ∀ s u, ‖x s (.inl u) * y s (.inl u)‖ ≤ Cz := by
    intro s u
    have h := Extract.norm_sq_le_of_gram (fun s => x s (.inl u) * y s (.inl u)) _ _ (h2 u u) s
    obtain ⟨a, i⟩ := u
    rw [Extract.vMain_self] at h
    have hd : seedV S.E S.δ i i ≤ ∑ j, |seedV S.E S.δ j j| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |seedV S.E S.δ j j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    have hite : (if i = S.p then γ * Xb a a else 0) ≤ 1 / 2 := by
      split_ifs
      · nlinarith [hXb1 a]
      · norm_num
    have ht21 : t ^ 2 ≤ 1 := by linarith
    have hsq : ‖x s (.inl (a, i)) * y s (.inl (a, i))‖ ^ 2 ≤ Cz - 1 := by
      rw [hCz]; linarith
    nlinarith [norm_nonneg (x s (.inl (a, i)) * y s (.inl (a, i)))]
  -- the cropped block vectors
  set Z : Fin r → Fin n → Fin S.m → ℂ :=
    fun s a => Extract.cropv τ (fun i => x s (.inl (a, i)) * y s (.inl (a, i))) with hZ
  have hsupp : ∀ s, (Finset.univ.filter fun a => Z s a ≠ 0).card ≤ k := by
    intro s
    have hpick : ∀ a, ∃ i, Z s a ≠ 0 → x s (.inl (a, i)) ≠ 0 := by
      intro a
      by_cases h : Z s a = 0
      · exact ⟨⟨0, by omega⟩, fun h' => absurd h h'⟩
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
        refine ⟨i, fun _ => ?_⟩
        simp only [hZ, Extract.cropv, Pi.zero_apply] at hi
        split_ifs at hi
        · exact left_ne_zero_of_mul hi
        · exact absurd rfl hi
    choose f hf using hpick
    refine le_trans (Finset.card_le_card_of_injOn (fun a => (.inl (a, f a) : Idx n S.m))
      ?_ ?_) (hwidth s)
    · intro a ha
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
      exact Or.inl (hf a ha)
    · intro a _ b _ hab
      simp only [Sum.inl.injEq, Prod.mk.injEq] at hab
      exact hab.1
  have hW1 : ∀ s a, Admissible S.h {i | Z s a i ≠ 0} := fun s a =>
    Extract.admissible_crop S.h (fun i => x s (.inl (a, i))) (fun i => y s (.inl (a, i))) τ C₀
      hτ hC₀ hCτ (fun i j hij =>
        Extract.term_le_of_sum _ (fun s => by positivity) (h3a a i j hij) s)
  have hW4 : ∀ s a b, a ≠ b → Z s b ≠ 0 → Admissible S.h (insert S.p {i | Z s a i ≠ 0}) :=
    fun s a b hab hvis =>
    Extract.admissible_crop_insert S.h S.p (fun i => x s (.inl (a, i)))
      (fun i => y s (.inl (a, i))) (fun i => x s (.inl (b, i))) (fun i => y s (.inl (b, i)))
      τ C₀ hτ hC₀ hCτ
      (fun i j hij => Extract.term_le_of_sum _ (fun s => by positivity) (h3a a i j hij) s)
      (fun i hip => Extract.term_le_of_sum _ (fun s => by positivity) (h3b a b i hab hip) s)
      (fun j hjp => Extract.term_le_of_sum _ (fun s => by positivity) (h3c a b j hab hjp) s)
      (fun i j hip hjp =>
        Extract.term_le_of_sum _ (fun s => by positivity) (h3d a b i j hab hip hjp) s)
      (fun i j hip hjp =>
        Extract.term_le_of_sum _ (fun s => by positivity) (h3d b a j i (Ne.symm hab) hjp hip) s)
      hvis
  -- the bound (2)
  have hr' : (r : ℝ) ≤ 21 * (n : ℝ) ^ 2 * (S.m : ℝ) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hr
    have h1 : 1 ≤ n * S.m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have : r ≤ 21 * n ^ 2 * S.m ^ 2 := by nlinarith
    exact_mod_cast this
  have hclose : ∀ a i b j, ‖∑ s, Z s a i * star (Z s b j) -
      (vMain S n Xb α' γ (a, i) (b, j) : ℂ)‖ ≤ C₁ * n ^ 2 * τ := by
    intro a i b j
    have e1 : ‖∑ s, Z s a i * star (Z s b j) -
        ∑ s, x s (.inl (a, i)) * y s (.inl (a, i)) * star (x s (.inl (b, j)) *
          y s (.inl (b, j)))‖ ≤ r * (2 * τ * Cz) :=
      Extract.norm_crop_gram_sub_le hτ.le (fun s => x s (.inl (a, i)) * y s (.inl (a, i)))
        (fun s => x s (.inl (b, j)) * y s (.inl (b, j))) Cz (fun s => hsize s _)
        (fun s => hsize s _)
    have e2 := h2 (a, i) (b, j)
    have e3 := norm_sub_le_norm_sub_add_norm_sub (∑ s, Z s a i * star (Z s b j))
      (∑ s, x s (.inl (a, i)) * y s (.inl (a, i)) * star (x s (.inl (b, j)) *
          y s (.inl (b, j)))) (vMain S n Xb α' γ (a, i) (b, j) : ℂ)
    have e4 : (r : ℝ) * (2 * τ * Cz) ≤ 21 * (n : ℝ) ^ 2 * (S.m : ℝ) ^ 2 * (2 * τ * Cz) := by
      gcongr
    have e5 : τ ≤ (n : ℝ) ^ 2 * τ := le_mul_of_one_le_left hτ.le (one_le_pow₀ hn')
    have e6 : C₁ * n ^ 2 * τ =
        21 * (n : ℝ) ^ 2 * (S.m : ℝ) ^ 2 * (2 * τ * Cz) + (n : ℝ) ^ 2 * τ := by
      rw [hC₁]; ring
    linarith
  -- the Gram step
  have hdα : 0 ≤ α' - S.α := by linarith
  have htr : ∑ i, S.W i i ≤ CW := by
    have h1 : ∑ i, S.W i i ≤ ∑ i, ∑ j, |S.W i j| := Finset.sum_le_sum fun i _ =>
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |S.W i j|)
        (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    rw [hCWd, Extract.wNorm]; linarith
  have hdiag : ∀ a, ∑ i, ∑ j, S.W i j * vMain S n Xb α' γ (a, j) (a, i) ≤
      γ * Xb a a + (α' - S.α) * CW := by
    intro a
    rw [Extract.sum_W_vMain_diag]
    have := mul_le_mul_of_nonneg_left htr hdα
    linarith
  obtain ⟨Xh, hXh, hbound⟩ := Extract.gram_step S hk Xb γ hγ0 (vMain S n Xb α' γ)
    ((α' - S.α) * CW) (C₁ * n ^ 2 * τ) (by positivity) (by positivity) Z hsupp hW1 hW4 hclose
    (fun a b hab => Extract.sum_W_vMain_off S n Xb α' γ hab) hdiag
  refine ⟨Xh, hXh, fun a b => (hbound a b).trans ?_⟩
  exact Extract.final_arith CW C₁ τ t S.α α' c₀ n hCW1 hC₁0 hτ hn' hc₀ hα'2 ht2

end FactorWidthTwoPptChannelCompositions
