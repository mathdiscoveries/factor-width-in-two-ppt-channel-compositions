/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.BaseGraph.Rounding
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Instances.Matrix

/-! # Weights with a nonnegative form on a graph without a large cut

The second step of the construction of the base graph. Let `(s i, t i)`, `i ∈ I`, be finitely many
pairs of distinct points of a finite set `V`, at least one, such that
`∑ i, x (s i) x (t i) > -|I| / 36` for all signs `x`: no cut contains almost all pairs. Then there
are weights `b v ≥ 0` with sum `48/25` and `w i ≥ 0` with sum `1` such that
`∑ v, b v z v² + 2 ∑ i, w i z (s i) z (t i) ≥ 0` for every real `z` (`exists_weights`).

If there were none, the compact convex set of the matrices of these forms would be disjoint from
the closed convex cone of the matrices with nonnegative form. A separating functional gives a
nonzero positive semidefinite matrix whose entry at every pair is less than `-24/25` times each
diagonal entry, and `exists_signs` turns it into signs that contradict the hypothesis.

A small increase of all weights makes them positive and rational and the form positive definite,
and keeps the sum of the vertex weights below `49/25` times that of the pair weights
(`exists_rat_weights`). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions.BaseGraph

open Finset Matrix

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

/-- The matrix of the form with diagonal weights `48/25 β v` and pair weights `w i`, as a linear
function of the weights. -/
noncomputable def weightMatrix (s t : I → V) : ((V → ℝ) × (I → ℝ)) →ₗ[ℝ] Matrix V V ℝ where
  toFun p := Matrix.of fun a b => (if a = b then 48 / 25 * p.1 a else 0) +
    ∑ i, p.2 i * ((if s i = a ∧ t i = b then 1 else 0) + (if t i = a ∧ s i = b then 1 else 0))
  map_add' p q := by
    ext a b
    simp only [of_apply, Matrix.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul,
      sum_add_distrib]
    split_ifs <;> ring
  map_smul' c p := by
    ext a b
    simp only [of_apply, Matrix.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_add, mul_sum, mul_ite, mul_zero, mul_assoc]
    congr 1
    split_ifs <;> ring

/-- The form of `weightMatrix`. -/
lemma weightMatrix_form (s t : I → V) (p : (V → ℝ) × (I → ℝ)) (z : V → ℝ) :
    ∑ a, ∑ b, z a * weightMatrix s t p a b * z b =
      ∑ v, 48 / 25 * p.1 v * z v ^ 2 + 2 * ∑ i, p.2 i * (z (s i) * z (t i)) := by
  have h1 : ∀ a b, z a * weightMatrix s t p a b * z b =
      (if a = b then 48 / 25 * p.1 a * (z a * z b) else 0) +
        ∑ i, ((if s i = a then (if t i = b then p.2 i * (z a * z b) else 0) else 0) +
          (if t i = a then (if s i = b then p.2 i * (z a * z b) else 0) else 0)) := by
    intro a b
    simp only [weightMatrix, LinearMap.coe_mk, AddHom.coe_mk, of_apply, mul_add, add_mul, mul_sum,
      sum_mul, sum_add_distrib]
    congr 1
    · split_ifs <;> ring
    · congr 1 <;> refine sum_congr rfl fun i _ => ?_
      · by_cases h1 : s i = a <;> by_cases h2 : t i = b <;> simp [h1, h2]; ring
      · by_cases h1 : t i = a <;> by_cases h2 : s i = b <;> simp [h1, h2]; ring
  simp only [h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have h2 : ∀ f g : I → V, ∑ a, ∑ b, ∑ i,
      (if f i = a then (if g i = b then p.2 i * (z a * z b) else 0) else 0) =
        ∑ i, p.2 i * (z (f i) * z (g i)) := by
    intro f g
    have : ∀ a, ∑ b, ∑ i, (if f i = a then (if g i = b then p.2 i * (z a * z b) else 0) else 0) =
        ∑ i, ∑ b, (if f i = a then (if g i = b then p.2 i * (z a * z b) else 0) else 0) :=
      fun a => sum_comm
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_eq_single (f i) fun a ha => by simp [Ne.symm ha]]
    simp
  rw [h2, h2]
  have h3 : ∑ i, p.2 i * (z (t i) * z (s i)) = ∑ i, p.2 i * (z (s i) * z (t i)) :=
    sum_congr rfl fun i _ => by ring
  rw [h3]
  simp only [sq]
  ring

/-- The matrices with nonnegative form, not necessarily symmetric. -/
def formCone (V : Type*) [Fintype V] : Set (Matrix V V ℝ) :=
  {M | ∀ z : V → ℝ, 0 ≤ ∑ a, ∑ b, z a * M a b * z b}

omit [DecidableEq V] in
/-- Needed for the separation in `exists_weights`. -/
lemma isClosed_formCone : IsClosed (formCone V) := by
  have : formCone V = ⋂ z : V → ℝ, {M | 0 ≤ ∑ a, ∑ b, z a * M a b * z b} := by
    ext M; simp [formCone]
  rw [this]
  refine isClosed_iInter fun z => isClosed_le continuous_const ?_
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_const.mul (continuous_id.matrix_elem a b)).mul continuous_const

omit [DecidableEq V] in
/-- The form is linear in the matrix. -/
lemma form_combo (M N : Matrix V V ℝ) (c d : ℝ) (z : V → ℝ) :
    ∑ a, ∑ b, z a * (c • M + d • N) a b * z b =
      c * ∑ a, ∑ b, z a * M a b * z b + d * ∑ a, ∑ b, z a * N a b * z b := by
  simp only [mul_sum, ← sum_add_distrib, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

omit [DecidableEq V] in
/-- Needed for the separation in `exists_weights`. -/
lemma convex_formCone : Convex ℝ (formCone V) := by
  intro M hM N hN c d hc hd _ z
  rw [form_combo]
  exact add_nonneg (mul_nonneg hc (hM z)) (mul_nonneg hd (hN z))

/-- The probability vectors on a finite type. -/
def probVec (J : Type*) [Fintype J] : Set (J → ℝ) := {p | (∀ j, 0 ≤ p j) ∧ ∑ j, p j = 1}

/-- Needed for the separation in `exists_weights`. -/
lemma isCompact_probVec (J : Type*) [Fintype J] : IsCompact (probVec J) := by
  refine (isCompact_univ_pi fun _ : J => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun p hp j _ => ⟨hp.1 j, ?_⟩
  · have : probVec J = (⋂ j, {p : J → ℝ | 0 ≤ p j}) ∩ {p | ∑ j, p j = 1} := by
      ext p; simp [probVec]
    rw [this]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)
  · rw [← hp.2]
    exact single_le_sum (fun k _ => hp.1 k) (mem_univ j)

/-- Needed for the separation in `exists_weights`. -/
lemma convex_probVec (J : Type*) [Fintype J] : Convex ℝ (probVec J) := by
  intro p hp q hq c d hc hd hcd
  refine ⟨fun j => add_nonneg (mul_nonneg hc (hp.1 j)) (mul_nonneg hd (hq.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2, hq.2,
    mul_one, hcd]

/-- The unit vectors are probability vectors. -/
lemma single_mem_probVec {J : Type*} [Fintype J] [DecidableEq J] (j : J) :
    (Pi.single j 1 : J → ℝ) ∈ probVec J :=
  ⟨fun k => by by_cases h : k = j <;> simp [h], by simp⟩

/-- Weights with a nonnegative form, for pairs that no choice of signs separates well. -/
theorem exists_weights [Nonempty I] (s t : I → V) (hst : ∀ i, s i ≠ t i)
    (hcut : ∀ x : V → Bool,
      -(1 / 36) * (Fintype.card I : ℝ) < ∑ i, sgn (x (s i)) * sgn (x (t i))) :
    ∃ (b : V → ℝ) (w : I → ℝ), (∀ v, 0 ≤ b v) ∧ (∀ i, 0 ≤ w i) ∧ ∑ v, b v = 48 / 25 ∧
      ∑ i, w i = 1 ∧
      ∀ z : V → ℝ, 0 ≤ ∑ v, b v * z v ^ 2 + 2 * ∑ i, w i * (z (s i) * z (t i)) := by
  classical
  by_contra hcon
  have : LocallyConvexSpace ℝ (Matrix V V ℝ) := Pi.locallyConvexSpace
  set K : Set (Matrix V V ℝ) :=
    weightMatrix s t '' (probVec V ×ˢ probVec I) with hK
  have hKc : IsCompact K := ((isCompact_probVec V).prod (isCompact_probVec I)).image
    (LinearMap.continuous_of_finiteDimensional _)
  have hKv : Convex ℝ K :=
    ((convex_probVec V).prod (convex_probVec I)).linear_image _
  have hdisj : Disjoint K (formCone V) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩ hp
    refine hcon ⟨fun v => 48 / 25 * p.1 v, p.2, fun v => mul_nonneg (by norm_num) (hp1.1 v),
      hp2.1, by rw [← mul_sum, hp1.2, mul_one], hp2.2, fun z => ?_⟩
    rw [← weightMatrix_form]
    exact hp z
  obtain ⟨f, u, c, hfK, huc, hfc⟩ :=
    geometric_hahn_banach_compact_closed hKv hKc convex_formCone isClosed_formCone hdisj
  have hc0 : c < 0 := by
    have := hfc 0 fun z => by simp
    simpa using this
  have hf0 : ∀ M ∈ formCone V, 0 ≤ f M := by
    intro M hM
    by_contra hneg
    push Not at hneg
    have h1 := hfc ((c / f M) • M) fun z => by
      have := form_combo M 0 (c / f M) 0 z
      simp only [smul_zero, add_zero, zero_mul] at this
      rw [this]
      exact mul_nonneg (div_nonneg_of_nonpos hc0.le hneg.le) (hM z)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne] at h1
    exact lt_irrefl _ h1
  -- the separating functional as a symmetric matrix
  set P : Matrix V V ℝ := Matrix.of fun a b => f (single a b 1) + f (single b a 1) with hPdef
  have hfM : ∀ M : Matrix V V ℝ, f M = ∑ a, ∑ b, M a b * f (single a b 1) := by
    intro M
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [show single a b (M a b) = M a b • single a b (1 : ℝ) by simp, map_smul, smul_eq_mul]
  have hPform : ∀ z : V → ℝ, 0 ≤ ∑ a, ∑ b, z a * P a b * z b := by
    intro z
    have h1 : vecMulVec z z ∈ formCone V := by
      intro y
      have : ∑ a, ∑ b, y a * vecMulVec z z a b * y b = (∑ a, y a * z a) ^ 2 := by
        rw [sq, sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [vecMulVec_apply]; ring
      rw [this]
      exact sq_nonneg _
    have h2 := hf0 _ h1
    rw [hfM] at h2
    have h3 : ∑ a, ∑ b, z a * P a b * z b =
        ∑ a, ∑ b, vecMulVec z z a b * f (single a b 1) +
          ∑ a, ∑ b, vecMulVec z z b a * f (single b a 1) := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
        simp only [hPdef, of_apply, vecMulVec_apply]; ring
    rw [h3, sum_comm (f := fun a b => vecMulVec z z b a * f (single b a 1))]
    linarith
  have hPsd : P.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext fun a b => ?_, fun z => ?_⟩
    · simp [hPdef, add_comm]
    · have := hPform z
      simpa only [star_trivial, dotProduct, mulVec, mul_sum, mul_assoc] using this
  have hPedge : ∀ v i, 24 / 25 * P v v + P (s i) (t i) < 0 := by
    intro v i
    have h1 := hfK (weightMatrix s t (Pi.single v 1, Pi.single i 1))
      ⟨_, ⟨single_mem_probVec v, single_mem_probVec i⟩, rfl⟩
    have h2 : weightMatrix s t (Pi.single v 1, Pi.single i 1) =
        (48 / 25 : ℝ) • single v v (1 : ℝ) + single (s i) (t i) 1 + single (t i) (s i) 1 := by
      ext a b
      simp only [weightMatrix, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Fintype.sum_eq_single i fun j hj => by simp [hj]]
      rw [add_assoc]
      congr 1
      · by_cases h1 : a = b
        · subst h1
          by_cases h2 : a = v
          · subst h2; simp
          · simp [h2, Ne.symm h2]
        · by_cases h2 : v = a
          · subst h2; simp [h1]
          · simp [h1, h2]
      · simp
    rw [h2, map_add, map_add, map_smul, smul_eq_mul] at h1
    simp only [hPdef, of_apply]
    linarith
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun v => P v v) ⟨s i₀, mem_univ _⟩
  have hdiag0 : ∀ v, 0 ≤ P v v := fun v => hPsd.diag_nonneg
  have hpos : 0 < P v₀ v₀ := by
    rcases (hdiag0 v₀).eq_or_lt with h | h
    · exfalso
      have hz : ∀ v, P v v = 0 := fun v =>
        le_antisymm (h ▸ hv₀ v (mem_univ v)) (hdiag0 v)
      have h1 := hPedge v₀ i₀
      rw [hz, mul_zero, zero_add] at h1
      have h2 := hPform (Pi.single (s i₀) 1 + Pi.single (t i₀) 1)
      have h3 : ∑ a, ∑ b, (Pi.single (s i₀) 1 + Pi.single (t i₀) 1 : V → ℝ) a * P a b *
          (Pi.single (s i₀) 1 + Pi.single (t i₀) 1 : V → ℝ) b =
          P (s i₀) (s i₀) + P (s i₀) (t i₀) + (P (t i₀) (s i₀) + P (t i₀) (t i₀)) := by
        simp [Pi.single_apply, add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite]
        ring
      have h4 : P (t i₀) (s i₀) = P (s i₀) (t i₀) := by simp [hPdef, add_comm]
      rw [h3, hz, hz, h4] at h2
      linarith
    · exact h
  obtain ⟨x, hx⟩ := exists_signs s t hst (P := (P v₀ v₀)⁻¹ • P)
    (hPsd.smul (inv_nonneg.mpr hpos.le))
    (fun v => by
      rw [Matrix.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hpos, mul_one]
      exact hv₀ v (mem_univ v))
    (fun i => by
      rw [Matrix.smul_apply, smul_eq_mul, inv_mul_le_iff₀ hpos]
      linarith [hPedge v₀ i])
  exact absurd (hcut x) (not_lt.mpr hx)

/-- Positive rational weights with a positive definite form, for pairs that no choice of signs
separates well. -/
theorem exists_rat_weights [Nonempty I] (s t : I → V) (hst : ∀ i, s i ≠ t i)
    (hcut : ∀ x : V → Bool,
      -(1 / 36) * (Fintype.card I : ℝ) < ∑ i, sgn (x (s i)) * sgn (x (t i))) :
    ∃ (b : V → ℚ) (w : I → ℚ), (∀ v, 0 < b v) ∧ (∀ i, 0 < w i) ∧
      ∑ v, (b v : ℝ) < 49 / 25 * ∑ i, (w i : ℝ) ∧
      ∀ z : V → ℝ, z ≠ 0 →
        0 < ∑ v, (b v : ℝ) * z v ^ 2 + 2 * ∑ i, (w i : ℝ) * (z (s i) * z (t i)) := by
  obtain ⟨b₀, w₀, hb0, hw0, hbs, hws, hform⟩ := exists_weights s t hst hcut
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Fintype.card V : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (Fintype.card I : ℝ) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ Nat.cast_nonneg _
  have hM0 : 0 ≤ M := hM ▸ Nat.cast_nonneg _
  obtain ⟨η, hη, hηs⟩ : ∃ η : ℝ, 0 < η ∧ n * ((2 * M + 1) * η) < 1 / 25 := by
    refine ⟨1 / (25 * (n * (2 * M + 1) + 1)), by positivity, ?_⟩
    rw [← mul_assoc, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hB : ∀ v, ∃ q : ℚ, b₀ v + 2 * M * η < q ∧ (q : ℝ) < b₀ v + (2 * M + 1) * η :=
    fun v => exists_rat_btwn (by linarith)
  have hW : ∀ i, ∃ q : ℚ, w₀ i < q ∧ (q : ℝ) < w₀ i + η := fun i => exists_rat_btwn (by linarith)
  choose b hb1 hb2 using hB
  choose w hw1 hw2 using hW
  have hMη : 0 ≤ 2 * M * η := by positivity
  refine ⟨b, w, fun v => ?_, fun i => ?_, ?_, fun z hz => ?_⟩
  · have : (0 : ℝ) < b v := by linarith [hb0 v, hb1 v]
    exact_mod_cast this
  · have : (0 : ℝ) < w i := (hw0 i).trans_lt (hw1 i)
    exact_mod_cast this
  · have h1 : ∑ v, (b v : ℝ) ≤ ∑ v, (b₀ v + (2 * M + 1) * η) := sum_le_sum fun v _ => (hb2 v).le
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hbs, ← hn] at h1
    have h2 : 1 ≤ ∑ i, (w i : ℝ) := hws ▸ sum_le_sum fun i _ => (hw1 i).le
    linarith
  · set Z := ∑ v, z v ^ 2 with hZ
    have hZv : ∀ v, z v ^ 2 ≤ Z := fun v =>
      single_le_sum (f := fun v => z v ^ 2) (fun _ _ => sq_nonneg _) (mem_univ v)
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hz
    have h1 : 2 * M * η * Z < ∑ v, ((b v : ℝ) - b₀ v) * z v ^ 2 := by
      rw [hZ, mul_sum]
      refine sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_right (by linarith [hb1 v])
        (sq_nonneg _)) ⟨v₀, mem_univ _, mul_lt_mul_of_pos_right (by linarith [hb1 v₀]) ?_⟩
      have : z v₀ ≠ 0 := hv₀
      positivity
    have h2 : ∀ i, -(η * Z) ≤ ((w i : ℝ) - w₀ i) * (z (s i) * z (t i)) := by
      intro i
      have hd0 : 0 ≤ (w i : ℝ) - w₀ i := by linarith [hw1 i]
      have hd1 : (w i : ℝ) - w₀ i ≤ η := by linarith [hw2 i]
      have h3 : -Z ≤ z (s i) * z (t i) := by
        nlinarith [hZv (s i), hZv (t i), sq_nonneg (z (s i) + z (t i))]
      have hZ0 : 0 ≤ Z := (sq_nonneg _).trans (hZv (s i))
      calc -(η * Z) ≤ -(((w i : ℝ) - w₀ i) * Z) := neg_le_neg (mul_le_mul_of_nonneg_right hd1 hZ0)
        _ = ((w i : ℝ) - w₀ i) * -Z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 hd0
    have h3 := sum_le_sum fun i (_ : i ∈ (univ : Finset I)) => h2 i
    rw [sum_const, card_univ, nsmul_eq_mul, ← hM] at h3
    have h4 := hform z
    simp only [sub_mul, sum_sub_distrib] at h1 h3
    linarith

end FactorWidthTwoPptChannelCompositions.BaseGraph
