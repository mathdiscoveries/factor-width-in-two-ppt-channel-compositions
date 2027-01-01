/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # The distance kernel of a rooted forest

Lemma 2.1 of the written proof, for a forest on a finite type `V` given by a parent map `par` and
a depth `dep` with `dep (par v) + 1 = dep v` whenever `dep v > 0` (the vertices of depth `0` are
the roots). The kernel is written as the Gram matrix
`K a b = ∑ c, w c · U a c · U b c`, where `U a c = (-α)^(dep a - dep c)` for an ancestor `c` of `a`
(and `0` otherwise), `w c = 1` at a root and `w c = 1 - α²` elsewhere.

* `quadForm_treeKernel`: `xᵀ K x = ∑ c, w c · y c²` with `y c = ∑ a, U a c · x a`.
* `treeKernel_lower`: if `x` vanishes outside a set `C` of at most `s` vertices and `α² < 1`, then
  `(1 - α²) ∑ x² ≤ (2 + 2 α² s) · xᵀ K x`. This replaces the bound `λ_min(K) ≥ β(α, Δ)` of the
  written proof: it holds for vectors supported on few vertices only, and needs no bound on the
  degrees, because at most `s` children of a vertex have a descendant in `C`.
* `treeKernel_eq`: if `i ≤ dep a`, `j ≤ dep b` and `par^[i] a = par^[j] b` is the deepest common
  ancestor of `a` and `b`, then `K a b = (-α)^(i + j)`.
-/

@[expose] public section

namespace FactorWidthTwoPptChannelCompositions.BaseGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `c` is an ancestor of `a` for the parent map `par` and depth `dep`: `c = par^[k] a` for some
`k ≤ dep a` (with `k = 0` allowed, so `a` is its own ancestor). -/
def IsAnc (par : V → V) (dep : V → ℕ) (a c : V) : Prop :=
  ∃ k ≤ dep a, par^[k] a = c

open Classical in
/-- The entry `U a c` of the triangular factor of the tree kernel: `(-α)^(dep a - dep c)` when `c`
is an ancestor of `a`, and `0` otherwise. -/
noncomputable def ancW (α : ℝ) (par : V → V) (dep : V → ℕ) (a c : V) : ℝ :=
  if IsAnc par dep a c then (-α) ^ (dep a - dep c) else 0

/-- The diagonal weight of the tree kernel: `1` at a vertex of depth `0`, `1 - α²` elsewhere. -/
noncomputable def rootW (α : ℝ) (dep : V → ℕ) (c : V) : ℝ :=
  if dep c = 0 then 1 else 1 - α ^ 2

/-- The kernel of Lemma 2.1 of the written proof in Gram form:
`K a b = ∑ c, rootW c · ancW a c · ancW b c`. -/
noncomputable def treeKernel (α : ℝ) (par : V → V) (dep : V → ℕ) (a b : V) : ℝ :=
  ∑ c, rootW α dep c * ancW α par dep a c * ancW α par dep b c

/-- The children of `c`: the vertices `c'` with `par c' = c` and `dep c' = dep c + 1`. -/
def children (par : V → V) (dep : V → ℕ) (c : V) : Finset V :=
  univ.filter fun c' => par c' = c ∧ dep c' = dep c + 1

variable {par : V → V} {dep : V → ℕ}

omit [Fintype V] [DecidableEq V] in
/-- Depth along the ancestor chain, used throughout the proof of Lemma 2.1. -/
lemma dep_iterate (hpar : ∀ v, 0 < dep v → dep (par v) + 1 = dep v) :
    ∀ (k : ℕ) (a : V), k ≤ dep a → dep (par^[k] a) + k = dep a := by
  intro k
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a hk
    have h1 := hpar a (by omega)
    have h2 := ih (par a) (by omega)
    rw [Function.iterate_succ_apply]
    omega

omit [Fintype V] [DecidableEq V] in
/-- Uniqueness step used throughout the proof of Lemma 2.1. -/
lemma anc_eq_of_dep (hpar : ∀ v, 0 < dep v → dep (par v) + 1 = dep v) {a c c' : V}
    (hc : IsAnc par dep a c) (hc' : IsAnc par dep a c') (h : dep c = dep c') : c = c' := by
  obtain ⟨k, hk, rfl⟩ := hc
  obtain ⟨k', hk', rfl⟩ := hc'
  have e1 := dep_iterate hpar k a hk
  have e2 := dep_iterate hpar k' a hk'
  have : k = k' := by omega
  rw [this]

omit [Fintype V] [DecidableEq V] in
/-- Used in the proof of Lemma 2.1. -/
lemma isAnc_self (a : V) : IsAnc par dep a a := ⟨0, Nat.zero_le _, rfl⟩

/-- The step `K M = I` of the proof of Lemma 2.1, as a column recursion of the triangular
factor. -/
lemma ancW_rec (hpar : ∀ v, 0 < dep v → dep (par v) + 1 = dep v) (α : ℝ) (a c : V) :
    ancW α par dep a c =
      (if a = c then 1 else 0) - α * ∑ c' ∈ children par dep c, ancW α par dep a c' := by
  by_cases hac : IsAnc par dep a c
  · obtain ⟨k, hk, rfl⟩ := hac
    rcases k with _ | k
    · have hz : ∑ c' ∈ children par dep a, ancW α par dep a c' = 0 := by
        refine sum_eq_zero fun c' hc' => ?_
        simp only [children, mem_filter, mem_univ, true_and] at hc'
        simp only [ancW, ite_eq_right_iff]
        rintro ⟨k', hk', rfl⟩
        have := dep_iterate hpar k' a hk'
        omega
      show ancW α par dep a a = (if a = a then 1 else 0) -
        α * ∑ c' ∈ children par dep a, ancW α par dep a c'
      rw [hz]
      simp [ancW, isAnc_self]
    · have ed := dep_iterate hpar (k + 1) a hk
      have ed' := dep_iterate hpar k a (by omega)
      have hne : a ≠ par^[k + 1] a := by
        intro h
        rw [← h] at ed
        omega
      have hmem : par^[k] a ∈ children par dep (par^[k + 1] a) := by
        simp only [children, mem_filter, mem_univ, true_and]
        refine ⟨(Function.iterate_succ_apply' par k a).symm, by omega⟩
      rw [sum_eq_single_of_mem _ hmem]
      · have h1 : IsAnc par dep a (par^[k + 1] a) := ⟨k + 1, hk, rfl⟩
        have h2 : IsAnc par dep a (par^[k] a) := ⟨k, by omega, rfl⟩
        simp only [ancW, h1, h2, ↓reduceIte, hne]
        have e3 : dep a - dep (par^[k + 1] a) = k + 1 := by omega
        have e4 : dep a - dep (par^[k] a) = k := by omega
        rw [e3, e4]
        ring
      · intro c' hc' hne'
        simp only [children, mem_filter, mem_univ, true_and] at hc'
        simp only [ancW, ite_eq_right_iff]
        intro hanc
        exact absurd (anc_eq_of_dep hpar hanc ⟨k, by omega, rfl⟩ (by omega)) hne'
  · have hne : a ≠ c := by
      rintro rfl
      exact hac (isAnc_self a)
    have hz : ∑ c' ∈ children par dep c, ancW α par dep a c' = 0 := by
      refine sum_eq_zero fun c' hc' => ?_
      simp only [children, mem_filter, mem_univ, true_and] at hc'
      simp only [ancW, ite_eq_right_iff]
      rintro ⟨k, hk, rfl⟩
      have := dep_iterate hpar k a hk
      exact absurd ⟨k + 1, by omega, by rw [Function.iterate_succ_apply', hc'.1]⟩ hac
    rw [hz]
    simp [ancW, hac, hne]

/-- The vector `y = Uᵀ x` of the proof of Lemma 2.1: `y c = ∑ a, ancW α par dep a c · x a`. -/
noncomputable def upSum (α : ℝ) (par : V → V) (dep : V → ℕ) (x : V → ℝ) (c : V) : ℝ :=
  ∑ a, ancW α par dep a c * x a

/-- The step `K M = I` of the proof of Lemma 2.1, read as the inversion of `y = Uᵀ x`. -/
lemma upSum_rec (hpar : ∀ v, 0 < dep v → dep (par v) + 1 = dep v) (α : ℝ) (x : V → ℝ)
    (c : V) :
    x c = upSum α par dep x c + α * ∑ c' ∈ children par dep c, upSum α par dep x c' := by
  have h : upSum α par dep x c =
      x c - α * ∑ c' ∈ children par dep c, upSum α par dep x c' := by
    unfold upSum
    simp_rw [ancW_rec hpar α _ c, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true, mul_assoc, ← mul_sum, sum_mul]
    rw [sum_comm]
  linarith

omit [DecidableEq V] in
/-- The rooted decomposition in the proof of Lemma 2.1, in Gram form. -/
lemma quadForm_treeKernel (α : ℝ) (x : V → ℝ) :
    ∑ a, ∑ b, x a * treeKernel α par dep a b * x b =
      ∑ c, rootW α dep c * upSum α par dep x c ^ 2 := by
  calc ∑ a, ∑ b, x a * treeKernel α par dep a b * x b
      = ∑ a, ∑ b, ∑ c, x a * (rootW α dep c * ancW α par dep a c * ancW α par dep b c) * x b := by
        simp only [treeKernel, mul_sum, sum_mul]
    _ = ∑ c, ∑ a, ∑ b, x a * (rootW α dep c * ancW α par dep a c * ancW α par dep b c) * x b := by
        exact (sum_congr rfl fun a _ => sum_comm).trans sum_comm
    _ = ∑ c, rootW α dep c * upSum α par dep x c ^ 2 := by
        refine sum_congr rfl fun c _ => ?_
        rw [sq, upSum, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun b _ => ?_
        ring

/-- A step of `treeKernel_lower`, the bound that replaces the Gershgorin step of Lemma 2.1. -/
lemma sum_children_le (f : V → ℝ) (hf : ∀ v, 0 ≤ f v) :
    ∑ c, ∑ c' ∈ children par dep c, f c' ≤ ∑ c', f c' := by
  simp only [children, sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun c' _ => ?_
  calc ∑ c, (if par c' = c ∧ dep c' = dep c + 1 then f c' else 0)
      ≤ ∑ c, (if par c' = c then f c' else 0) := by
        refine sum_le_sum fun c _ => ?_
        split_ifs with h1 h2 <;> first | exact le_rfl | exact hf c' | exact absurd h1.1 h2
    _ = f c' := by simp

/-- Lemma 2.1 of the written proof, for vectors supported on at most `s` vertices, with the constant
`(1 - α²) / (2 + 2 α² s)` in place of `β(α, Δ)`. -/
theorem treeKernel_lower (hpar : ∀ v, 0 < dep v → dep (par v) + 1 = dep v) {α : ℝ} {s : ℕ}
    (hα : α ^ 2 < 1) (x : V → ℝ) (C : Finset V) (hC : C.card ≤ s) (hx : ∀ v ∉ C, x v = 0) :
    (1 - α ^ 2) * ∑ c, x c ^ 2 ≤
      (2 + 2 * α ^ 2 * s) * ∑ a, ∑ b, x a * treeKernel α par dep a b * x b := by
  classical
  set y := upSum α par dep x with hy
  -- at most `s` children of a vertex have a descendant in `C`
  have hch : ∀ c, ((children par dep c).filter fun c' => y c' ≠ 0).card ≤ s := by
    intro c
    refine le_trans ?_ hC
    have hdesc : ∀ c', y c' ≠ 0 → ∃ a ∈ C, IsAnc par dep a c' := by
      intro c' hc'
      by_contra hcon
      push Not at hcon
      refine hc' (sum_eq_zero fun a _ => ?_)
      by_cases ha : a ∈ C
      · simp [ancW, hcon a ha]
      · rw [hx a ha, mul_zero]
    choose! d hd1 hd2 using hdesc
    refine card_le_card_of_injOn d (fun c' hc' => hd1 c' (mem_filter.mp hc').2) ?_
    intro c₁ h₁ c₂ h₂ h12
    have h₁' := mem_filter.mp (mem_coe.mp h₁)
    have h₂' := mem_filter.mp (mem_coe.mp h₂)
    have e₁ := (mem_filter.mp h₁'.1).2.2
    have e₂ := (mem_filter.mp h₂'.1).2.2
    have a₁ := hd2 c₁ h₁'.2
    rw [h12] at a₁
    exact anc_eq_of_dep hpar a₁ (hd2 c₂ h₂'.2) (e₁.trans e₂.symm)
  have hx2 : ∀ c, x c ^ 2 ≤
      2 * y c ^ 2 + 2 * α ^ 2 * s * ∑ c' ∈ children par dep c, y c' ^ 2 := by
    intro c
    rw [upSum_rec hpar α x c]
    set S := ∑ c' ∈ children par dep c, y c' with hS
    have hS' : S = ∑ c' ∈ (children par dep c).filter fun c' => y c' ≠ 0, y c' :=
      (sum_filter_ne_zero _).symm
    have hcs := sq_sum_le_card_mul_sum_sq
      (s := (children par dep c).filter fun c' => y c' ≠ 0) (f := y)
    rw [← hS'] at hcs
    have hcard : (((children par dep c).filter fun c' => y c' ≠ 0).card : ℝ) ≤ s := by
      exact_mod_cast hch c
    have hle : ∑ c' ∈ (children par dep c).filter fun c' => y c' ≠ 0, y c' ^ 2 ≤
        ∑ c' ∈ children par dep c, y c' ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hnn : 0 ≤ ∑ c' ∈ (children par dep c).filter fun c' => y c' ≠ 0, y c' ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have h1 : (y c + α * S) ^ 2 ≤ 2 * y c ^ 2 + 2 * α ^ 2 * S ^ 2 := by
      nlinarith [sq_nonneg (y c - α * S)]
    have h2 : S ^ 2 ≤ s * ∑ c' ∈ children par dep c, y c' ^ 2 :=
      hcs.trans ((mul_le_mul_of_nonneg_right hcard hnn).trans
        (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)))
    nlinarith [sq_nonneg α]
  have hsum : ∑ c, x c ^ 2 ≤ (2 + 2 * α ^ 2 * s) * ∑ c, y c ^ 2 := by
    calc ∑ c, x c ^ 2
        ≤ ∑ c, (2 * y c ^ 2 + 2 * α ^ 2 * s * ∑ c' ∈ children par dep c, y c' ^ 2) :=
          sum_le_sum fun c _ => hx2 c
      _ = 2 * ∑ c, y c ^ 2 +
            2 * α ^ 2 * s * ∑ c, ∑ c' ∈ children par dep c, y c' ^ 2 := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ 2 * ∑ c, y c ^ 2 + 2 * α ^ 2 * s * ∑ c, y c ^ 2 := by
          have hsc := sum_children_le (par := par) (dep := dep) (fun c' => y c' ^ 2)
            fun _ => sq_nonneg _
          have hp : (0 : ℝ) ≤ 2 * α ^ 2 * s := by positivity
          linarith [mul_le_mul_of_nonneg_left hsc hp]
      _ = (2 + 2 * α ^ 2 * s) * ∑ c, y c ^ 2 := by ring
  have hquad : (1 - α ^ 2) * ∑ c, y c ^ 2 ≤
      ∑ a, ∑ b, x a * treeKernel α par dep a b * x b := by
    rw [quadForm_treeKernel, mul_sum]
    refine sum_le_sum fun c _ => ?_
    unfold rootW
    split_ifs
    · nlinarith [sq_nonneg (y c), sq_nonneg α]
    · exact le_rfl
  have hpos : 0 ≤ 1 - α ^ 2 := by linarith
  have hD : 0 ≤ 2 + 2 * α ^ 2 * (s : ℝ) := by positivity
  calc (1 - α ^ 2) * ∑ c, x c ^ 2
      ≤ (1 - α ^ 2) * ((2 + 2 * α ^ 2 * s) * ∑ c, y c ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hpos
    _ = (2 + 2 * α ^ 2 * s) * ((1 - α ^ 2) * ∑ c, y c ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hquad hD

/-- The step `K M = I` of the proof of Lemma 2.1, read along an ancestor chain. -/
lemma sum_rootW_chain (α : ℝ) (d : ℕ) :
    ∑ l ∈ range (d + 1), (if d - l = 0 then (1 : ℝ) else 1 - α ^ 2) * (α ^ 2) ^ l = 1 := by
  rw [sum_range_succ, Nat.sub_self]
  simp only [↓reduceIte, one_mul]
  have h : ∑ l ∈ range d, (if d - l = 0 then (1 : ℝ) else 1 - α ^ 2) * (α ^ 2) ^ l =
      ∑ l ∈ range d, (1 - α ^ 2) * (α ^ 2) ^ l := by
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl
    simp only [show d - l ≠ 0 by omega, ↓reduceIte]
  rw [h, ← mul_sum]
  have := geom_sum_mul (α ^ 2) d
  linarith

/-- The entries of the kernel of Lemma 2.1 written in Gram form. -/
theorem treeKernel_eq (hpar : ∀ v, 0 < dep v → dep (par v) + 1 = dep v) (α : ℝ) {a b : V}
    {i j : ℕ} (hi : i ≤ dep a) (hj : j ≤ dep b) (hm : par^[i] a = par^[j] b)
    (hdeep : 0 < i → 0 < j → par^[i - 1] a ≠ par^[j - 1] b) :
    treeKernel α par dep a b = (-α) ^ (i + j) := by
  set m := par^[i] a with hmdef
  set d := dep m with hd
  have ea : d + i = dep a := dep_iterate hpar i a hi
  have eb : d + j = dep b := by rw [hd, hm]; exact dep_iterate hpar j b hj
  have hchain : ∀ l, l ≤ d → par^[l] m = par^[l + i] a ∧ par^[l] m = par^[l + j] b := by
    intro l _
    refine ⟨by rw [Function.iterate_add_apply], by rw [Function.iterate_add_apply, ← hm]⟩
  have hdepl : ∀ l, l ≤ d → dep (par^[l] m) + l = d := fun l hl => dep_iterate hpar l m hl
  -- the common ancestors are exactly the ancestors of `m`
  have hcommon : ∀ c, IsAnc par dep a c → IsAnc par dep b c →
      c ∈ (range (d + 1)).image fun l => par^[l] m := by
    rintro c ⟨k, hk, rfl⟩ ⟨k', hk', hc⟩
    have e1 := dep_iterate hpar k a hk
    have e2 := dep_iterate hpar k' b hk'
    rw [hc] at e2
    by_cases hik : i ≤ k
    · refine mem_image.mpr ⟨k - i, mem_range.mpr (by omega), ?_⟩
      rw [hmdef, ← Function.iterate_add_apply, Nat.sub_add_cancel hik]
    · exfalso
      have hjk : k' < j := by omega
      refine hdeep (by omega) (by omega) ?_
      have h1 : par^[i - 1] a = par^[i - 1 - k] (par^[k] a) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have h2 : par^[j - 1] b = par^[j - 1 - k'] (par^[k'] b) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      rw [h1, h2, hc]
      congr 1
      omega
  have hinj : Set.InjOn (fun l => par^[l] m) (↑(Finset.range (d + 1)) : Set ℕ) := by
    intro l hl l' hl' h
    simp only [coe_range, Set.mem_Iio] at hl hl'
    have e1 := hdepl l (by omega)
    have e2 := hdepl l' (by omega)
    simp only at h
    rw [h] at e1
    omega
  unfold treeKernel
  rw [← sum_subset (subset_univ ((range (d + 1)).image fun l => par^[l] m))]
  · rw [sum_image hinj]
    have hterm : ∀ l ∈ range (d + 1),
        rootW α dep (par^[l] m) * ancW α par dep a (par^[l] m) * ancW α par dep b (par^[l] m) =
          (-α) ^ (i + j) * ((if d - l = 0 then (1 : ℝ) else 1 - α ^ 2) * (α ^ 2) ^ l) := by
      intro l hl
      rw [mem_range] at hl
      obtain ⟨ha, hb⟩ := hchain l (by omega)
      have e := hdepl l (by omega)
      have hA : IsAnc par dep a (par^[l] m) := ⟨l + i, by omega, ha.symm⟩
      have hB : IsAnc par dep b (par^[l] m) := ⟨l + j, by omega, hb.symm⟩
      have e3 : dep (par^[l] m) = d - l := by omega
      simp only [rootW, ancW, hA, hB, ↓reduceIte, e3]
      rw [show dep a - (d - l) = i + l by omega, show dep b - (d - l) = j + l by omega]
      have hsq : (-α) ^ l * (-α) ^ l = (α ^ 2) ^ l := by
        rw [← mul_pow]; congr 1; ring
      have : (-α) ^ (i + l) * (-α) ^ (j + l) = (-α) ^ (i + j) * (α ^ 2) ^ l := by
        rw [pow_add, pow_add, pow_add, ← hsq]; ring
      rw [mul_assoc, this]
      ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_rootW_chain, mul_one]
  · intro c _ hc
    by_cases hA : IsAnc par dep a c
    · by_cases hB : IsAnc par dep b c
      · exact absurd (hcommon c hA hB) hc
      · simp [ancW, hB]
    · simp [ancW, hA]

end FactorWidthTwoPptChannelCompositions.BaseGraph
