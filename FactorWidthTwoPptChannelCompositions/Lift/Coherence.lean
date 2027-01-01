/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Lift.Graph
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic

/-! # The coherence matrix of the lift

Section 2.6 of the written proof, for the lift of `Lift/Graph.lean` and any weights. The weak pairs
are `(a e h, f e)` and `(f e, a e h)`; the strong pairs are the other adjacent pairs. For a field
`K`, weights `b v` of the vertices and `w e` of the edges in `K`, and `σ : K`, `coh K b w σ` is the
matrix `E = R₀ + σ Λ`: `b v` on the diagonal at the root of `v`, `w e` at the two weak pairs of `e`,
and `σ` times the Laplacian `Λ` of the strong pairs. The written proof has `b v = 1` and
`w e = 1/9`.

We prove: `E` is symmetric; for `σ > 0`, `b v > 0` and `w e > 0` in an ordered field its diagonal is
positive and `E x y ≠ 0` exactly when `x = y` or `x` and `y` are adjacent; the rational `E`, read
over `ℝ`, is the real `E` for the same weights; strong pairs lie in one fibre; and a function equal
at the two ends of every strong pair takes at each point its value at the root of the fibre of
that point. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift
namespace Pt

universe u

variable {n₀ h : ℕ} {Ed : Type u} (src tgt : Ed → Fin n₀)

open Classical

/-- The weak pairs (Section 2.4): `(a e h, f e)` and `(f e, a e h)`. -/
def Weak : Pt n₀ h Ed → Pt n₀ h Ed → Prop
  | .a e i _, .f e' => e = e' ∧ i = h
  | .f e, .a e' i _ => e = e' ∧ i = h
  | _, _ => False

/-- The roots: `IsRoot x` holds exactly for `x = root v`. -/
def IsRoot : Pt n₀ h Ed → Prop
  | .root _ => True
  | _ => False

/-- The diagonal entry of `R₀`: `b v` at the root of `v`, and `0` elsewhere. -/
def rootWt {K : Type*} [Zero K] (b : Fin n₀ → K) : Pt n₀ h Ed → K
  | .root v => b v
  | _ => 0

/-- The weight `w e` of the edge `e` at the points `a e i` and `f e`, and `0` at the other points.
It is used at weak pairs only. -/
def weakWt {K : Type*} [Zero K] (w : Ed → K) : Pt n₀ h Ed → K
  | .a e _ _ => w e
  | .f e => w e
  | _ => 0

/-- Used for the symmetry of `E`. -/
theorem weakWt_eq {K : Type*} [Zero K] (w : Ed → K) {x y : Pt n₀ h Ed} (hw : Weak x y) :
    weakWt w y = weakWt w x := by
  cases x <;> cases y <;> simp only [Weak] at hw <;> simp only [weakWt, hw.1]

/-- The strong pairs: adjacent pairs that are not weak (Section 2.4). -/
def Strong (x y : Pt n₀ h Ed) : Prop := adj src tgt x y ∧ ¬ Weak x y

/-- The weak pairs are symmetric (Section 2.4). -/
theorem weak_symm {x y : Pt n₀ h Ed} (hw : Weak x y) : Weak y x := by
  cases x <;> cases y <;> simp only [Weak] at hw ⊢ <;> exact ⟨hw.1.symm, hw.2⟩

/-- Weak pairs are adjacent (Section 2.4). -/
theorem adj_of_weak {x y : Pt n₀ h Ed} (hw : Weak x y) : adj src tgt x y := by
  cases x <;> cases y <;> simp only [Weak] at hw <;> simp only [adj, step, hw, and_self,
    true_or, or_true]

/-- The strong pairs are symmetric (Section 2.4). -/
theorem strong_symm {x y : Pt n₀ h Ed} (hs : Strong src tgt x y) : Strong src tgt y x :=
  ⟨adj_symm src tgt _ _ hs.1, fun hw => hs.2 (weak_symm hw)⟩

/-- Used for the diagonal of `E` (Section 2.6). -/
theorem not_weak_self (x : Pt n₀ h Ed) : ¬ Weak x x := by
  cases x <;> simp [Weak]

/-- Used for the diagonal of `E` (Section 2.6), from (O1) of Lemma 2.3. -/
theorem not_adj_self (x : Pt n₀ h Ed) : ¬ adj src tgt x x :=
  fun hx => order1 src tgt x x hx rfl

/-- Used for the diagonal of `E` (Section 2.6). -/
theorem not_strong_self (x : Pt n₀ h Ed) : ¬ Strong src tgt x x :=
  fun hx => not_adj_self src tgt x hx.1

/-- Strong pairs lie in one fibre (Section 2.4). -/
theorem fib_eq_of_strong {x y : Pt n₀ h Ed} (hs : Strong src tgt x y) :
    fib src tgt x = fib src tgt y := by
  obtain ⟨hadj, hw⟩ := hs
  cases x <;> cases y <;> simp only [adj, step, Weak, fib, false_or, or_false] at hadj hw ⊢ <;>
    first
      | (obtain ⟨rfl, -⟩ := hadj; rfl)
      | (obtain ⟨-, rfl⟩ := hadj; rfl)
      | exact absurd hadj hw
      | exact absurd ⟨hadj.1.symm, hadj.2⟩ hw

/-- Section 2.6 of the written proof: every vertex is an end of a strong edge (stated for the
points other than the roots). -/
theorem exists_strong (x : Pt n₀ h Ed) (hx : ¬ IsRoot x) : ∃ y, Strong src tgt x y := by
  cases x with
  | root v => exact absurd trivial hx
  | a e i hi =>
    rcases i with _ | k
    · exact ⟨.root (src e), by simp [Strong, adj, step, Weak]⟩
    · exact ⟨.c e k (by omega), by simp [Strong, adj, step, Weak]⟩
  | b e i hi => exact ⟨.a e i hi.le, by simp [Strong, adj, step, Weak]⟩
  | c e i hi => exact ⟨.b e i hi, by simp [Strong, adj, step, Weak]⟩
  | f e => exact ⟨.root (tgt e), by simp [Strong, adj, step, Weak]⟩

/-- Section 2.4 of the written proof: each fibre is connected by strong edges. -/
theorem eq_root_of_strong {M : Type*} (z : Pt n₀ h Ed → M)
    (hz : ∀ x y, Strong src tgt x y → z x = z y) (x : Pt n₀ h Ed) :
    z x = z (.root (fib src tgt x)) := by
  have ha : ∀ e i (hi : i ≤ h), z (.a e i hi) = z (.root (src e)) := by
    intro e i
    induction i with
    | zero => intro hi; exact hz _ _ (by simp [Strong, adj, step, Weak])
    | succ k ih =>
      intro hi
      rw [← ih (by omega)]
      calc z (.a e (k + 1) hi) = z (.c e k (by omega)) :=
            hz _ _ (by simp [Strong, adj, step, Weak])
        _ = z (.b e k (by omega)) := hz _ _ (by simp [Strong, adj, step, Weak])
        _ = z (.a e k (by omega)) := hz _ _ (by simp [Strong, adj, step, Weak])
  cases x with
  | root v => rfl
  | a e i hi => exact ha e i hi
  | b e i hi =>
    simp only [fib]
    rw [← ha e i hi.le]
    exact hz _ _ (by simp [Strong, adj, step, Weak])
  | c e i hi =>
    simp only [fib]
    rw [← ha e i hi.le]
    calc z (.c e i hi) = z (.b e i hi) := hz _ _ (by simp [Strong, adj, step, Weak])
      _ = z (.a e i hi.le) := hz _ _ (by simp [Strong, adj, step, Weak])
  | f e => exact hz _ _ (by simp [Strong, adj, step, Weak, fib])

variable [Fintype Ed]

/-- Sums over the points of the lift, used in Sections 2.6 and 2.8. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (g : Pt n₀ h Ed → M) :
    ∑ x, g x = ∑ v, g (.root v) + (∑ e, ∑ i : Fin (h + 1), g (.a e i (by omega)) +
      (∑ e, ∑ i : Fin h, g (.b e i i.isLt) + (∑ e, ∑ i : Fin h, g (.c e i i.isLt) +
      ∑ e, g (.f e)))) := by
  rw [Fintype.sum_equiv equivSum g (fun y => g (equivSum.symm y)) (fun x => by simp)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

/-- The number of strong neighbours of a point, the diagonal entry of `Λ`. -/
noncomputable def sdeg (x : Pt n₀ h Ed) : ℕ := (Finset.univ.filter (Strong src tgt x)).card

/-- The matrix `E = R₀ + σ Λ` of Section 2.6, over a field `K`: `b v` on the diagonal at the root of
`v`, `w e` at the weak pairs of `e`, and `σ` times the Laplacian `Λ` of the strong pairs (diagonal
entry the number of strong neighbours, entry `-1` at strong pairs). -/
noncomputable def coh (K : Type*) [Field K] (b : Fin n₀ → K) (w : Ed → K) (σ : K) :
    Matrix (Pt n₀ h Ed) (Pt n₀ h Ed) K :=
  Matrix.of fun x y =>
    (if x = y then rootWt b x + σ * (sdeg src tgt x : K) else 0) +
    (if Weak x y then weakWt w x else 0) - (if Strong src tgt x y then σ else 0)

/-- Section 2.6 of the written proof, `E_uu > 0`. -/
theorem one_le_sdeg (x : Pt n₀ h Ed) (hx : ¬ IsRoot x) : 1 ≤ sdeg src tgt x := by
  classical
  obtain ⟨y, hy⟩ := exists_strong src tgt x hx
  unfold sdeg
  exact Finset.card_pos.mpr ⟨y, by simp [hy]⟩

variable {K : Type*} [Field K] (b : Fin n₀ → K) (w : Ed → K)

/-- The diagonal of `E` (Section 2.6). -/
theorem coh_self (σ : K) (x : Pt n₀ h Ed) :
    coh src tgt K b w σ x x = rootWt b x + σ * (sdeg src tgt x : K) := by
  simp [coh, not_weak_self, not_strong_self]

/-- The off-diagonal entries of `E` (Section 2.6). -/
theorem coh_ne (σ : K) {x y : Pt n₀ h Ed} (hxy : x ≠ y) :
    coh src tgt K b w σ x y =
      (if Weak x y then weakWt w x else 0) - (if Strong src tgt x y then σ else 0) := by
  simp [coh, hxy]

/-- `E` is symmetric (Section 2.6). -/
theorem coh_symm (σ : K) (x y : Pt n₀ h Ed) : coh src tgt K b w σ y x = coh src tgt K b w σ x y := by
  by_cases hxy : x = y
  · rw [hxy]
  · rw [coh_ne src tgt b w σ hxy, coh_ne src tgt b w σ (Ne.symm hxy)]
    have h2 : Strong src tgt y x ↔ Strong src tgt x y :=
      ⟨strong_symm src tgt, strong_symm src tgt⟩
    by_cases h1 : Weak x y
    · simp only [h1, weak_symm h1, h2, weakWt_eq w h1]
    · have h1' : ¬ Weak y x := fun h' => h1 (weak_symm h')
      simp only [h1, h1', h2, ite_false]

/-- The diagonal of `E` is positive (Section 2.6). -/
theorem coh_self_pos [LinearOrder K] [IsStrictOrderedRing K] (hb : ∀ v, 0 < b v) {σ : K}
    (hσ : 0 < σ) (x : Pt n₀ h Ed) : 0 < coh src tgt K b w σ x x := by
  rw [coh_self]
  by_cases hx : IsRoot x
  · have h1 : 0 < rootWt b x := by
      cases x <;> first | exact hb _ | exact absurd hx id
    have : (0 : K) ≤ σ * (sdeg src tgt x : K) := by positivity
    linarith
  · have h0 : rootWt b x = 0 := by
      cases x <;> first | rfl | exact absurd trivial hx
    rw [h0, zero_add]
    have : (1 : K) ≤ (sdeg src tgt x : K) := by exact_mod_cast one_le_sdeg src tgt x hx
    nlinarith

/-- `E_uz ≠ 0` exactly when `z ∈ N[u]` (Section 2.6). -/
theorem coh_ne_zero_iff [LinearOrder K] [IsStrictOrderedRing K] (hb : ∀ v, 0 < b v)
    (hwt : ∀ e, 0 < w e) {σ : K} (hσ : 0 < σ) (x y : Pt n₀ h Ed) :
    coh src tgt K b w σ x y ≠ 0 ↔ x = y ∨ adj src tgt x y := by
  by_cases hxy : x = y
  · subst hxy
    simp only [true_or, iff_true]
    exact (coh_self_pos src tgt b w hb hσ x).ne'
  · rw [coh_ne src tgt b w σ hxy]
    simp only [hxy, false_or]
    by_cases hw : Weak x y
    · have hs : ¬ Strong src tgt x y := fun hs => hs.2 hw
      have h1 : weakWt w x ≠ 0 := by
        cases x <;> cases y <;> simp only [Weak] at hw <;> exact (hwt _).ne'
      simp [hw, hs, adj_of_weak src tgt hw, h1]
    · by_cases hs : Strong src tgt x y
      · simp [hw, hs, hs.1, hσ.ne']
      · have ha : ¬ adj src tgt x y := fun ha => hs ⟨ha, hw⟩
        simp [hw, hs, ha]

/-- The rational matrix `E` of Section 2.6, read over `ℝ`. -/
theorem coh_map_cast (b : Fin n₀ → ℚ) (w : Ed → ℚ) (σ : ℚ) :
    (coh (h := h) src tgt ℚ b w σ).map ((↑) : ℚ → ℝ) =
      coh src tgt ℝ (fun v => (b v : ℝ)) (fun e => (w e : ℝ)) (σ : ℝ) := by
  have h1 : ∀ x : Pt n₀ h Ed, ((rootWt b x : ℚ) : ℝ) = rootWt (fun v => (b v : ℝ)) x := by
    intro x; cases x <;> simp [rootWt]
  have h2 : ∀ x : Pt n₀ h Ed, ((weakWt w x : ℚ) : ℝ) = weakWt (fun e => (w e : ℝ)) x := by
    intro x; cases x <;> simp [weakWt]
  ext x y
  simp only [Matrix.map_apply, coh, Matrix.of_apply, ← h1, ← h2]
  split_ifs <;> push_cast <;> ring

end Pt
end Lift
end FactorWidthTwoPptChannelCompositions
