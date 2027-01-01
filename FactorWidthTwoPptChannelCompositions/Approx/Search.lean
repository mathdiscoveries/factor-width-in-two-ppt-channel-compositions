/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Arith
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

/-! # The grid search for rational upper bounds of `α`

The search that replaces the bisection of step 3 of the map of Theorem C (Section 5 of the
written proof). For fixed data (an order `m`, a number `r` of vectors, a rational matrix `Vq`, a
pattern `P` of free entries and two numbers `B`, `K`) and an input `j`, put `N = K (j + 1)`. The
candidates are the lists `c` of `r m` integers, the entry at position `(s, u)` in `[-B N, B N]`
when `P s u` holds and `0` otherwise. A candidate gives the vectors `w_s u = c_(s, u) / N`, the
residue `R = Vq - ∑ s, w_s w_sᵀ` and the value `certVal`, the least `a ≥ 0` with
`∑_{v ≠ u} |R u v| ≤ R u u + a` for every `u`. `approxVal` is the least value over all
candidates. It is computed in time polynomial in `j` (`polyTime_approxVal`): the number of
candidates is `(2 B N + 1)` to a fixed power. -/
@[expose] public section
noncomputable section
namespace FactorWidthTwoPptChannelCompositions
namespace Approx

open Function

/-! ## Products of lists and maxima over `Fin n` -/

/-- The list of all lists `[x_0, …, x_(n-1)]` with each `x_i` taken from the list `o i`, one
member for each choice of positions in the lists `o i`, ordered lexicographically by these
positions. -/
def sectionsFn : (n : ℕ) → (Fin n → List ℤ) → List (List ℤ)
  | 0, _ => [[]]
  | n + 1, o => (o 0).flatMap fun x => (sectionsFn n fun i => o i.succ).map (x :: ·)

/-- Needed for the soundness of the search in step 3 of the map of Theorem C (replaced). -/
theorem getD_mem_of_mem_sectionsFn : ∀ {n : ℕ} {o : Fin n → List ℤ} {c : List ℤ},
    c ∈ sectionsFn n o → ∀ i : Fin n, c.getD i 0 ∈ o i
  | 0, _, _, _, i => i.elim0
  | n + 1, o, c, hc, i => by
    simp only [sectionsFn, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨x, hx, c', hc', rfl⟩ := hc
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hx
    · simpa using getD_mem_of_mem_sectionsFn hc' i

/-- Needed for the completeness of the search in step 3 of the map of Theorem C (replaced). -/
theorem ofFn_mem_sectionsFn : ∀ {n : ℕ} {o : Fin n → List ℤ} (g : Fin n → ℤ),
    (∀ i, g i ∈ o i) → List.ofFn g ∈ sectionsFn n o
  | 0, _, _, _ => by simp [sectionsFn]
  | n + 1, o, g, hg => by
    simp only [sectionsFn, List.mem_flatMap, List.mem_map, List.ofFn_succ]
    exact ⟨g 0, hg 0, _, ofFn_mem_sectionsFn (fun i => g i.succ) (fun i => hg i.succ), rfl⟩

/-- The largest of `0, g 0, …, g (n - 1)`. -/
def finMax : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, g => max (g 0) (finMax n fun i => g i.succ)

/-- Needed for the soundness of the search in step 3 of the map of Theorem C (replaced). -/
theorem le_finMax : ∀ {n : ℕ} (g : Fin n → ℚ) (i : Fin n), g i ≤ finMax n g
  | 0, _, i => i.elim0
  | n + 1, g, i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact le_max_left _ _
    · exact (le_finMax (fun i => g i.succ) i).trans (le_max_right _ _)

/-- Needed for the completeness of the search in step 3 of the map of Theorem C (replaced). -/
theorem finMax_cast_le : ∀ {n : ℕ} (g : Fin n → ℚ) {x : ℝ}, 0 ≤ x → (∀ i, (g i : ℝ) ≤ x) →
    (finMax n g : ℝ) ≤ x
  | 0, _, _, hx, _ => by simpa [finMax] using hx
  | n + 1, g, x, hx, hg => by
    simp only [finMax, Rat.cast_max, max_le_iff]
    exact ⟨hg 0, finMax_cast_le (fun i => g i.succ) hx fun i => hg i.succ⟩

/-- Needed for the upper bound of the computed value in step 3 of the map of Theorem C
(replaced). -/
theorem foldl_min_le {l : List ℚ} {y : ℚ} (hy : y ∈ l) : l.foldl min (l.headD 0) ≤ y := by
  have key : ∀ (l : List ℚ) (s : ℚ), l.foldl min s ≤ s ∧ ∀ y ∈ l, l.foldl min s ≤ y := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons x l ih =>
      intro s
      obtain ⟨h1, h2⟩ := ih (min s x)
      refine ⟨h1.trans (min_le_left _ _), ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h1.trans (min_le_right _ _)
      · exact h2 y hy
  exact (key l _).2 y hy

/-- Needed for the lower bound of the computed value in step 3 of the map of Theorem C
(replaced). -/
theorem le_foldl_min {l : List ℚ} {b : ℝ} (hl : l ≠ []) (hb : ∀ y ∈ l, b ≤ (y : ℝ)) :
    b ≤ ((l.foldl min (l.headD 0) : ℚ) : ℝ) := by
  have key : ∀ (l : List ℚ) (s : ℚ), b ≤ (s : ℝ) → (∀ y ∈ l, b ≤ (y : ℝ)) →
      b ≤ ((l.foldl min s : ℚ) : ℝ) := by
    intro l
    induction l with
    | nil => intro s hs _; simpa using hs
    | cons x l ih =>
      intro s hs hl
      refine ih _ ?_ fun y hy => hl y (List.mem_cons_of_mem _ hy)
      rw [Rat.cast_min]
      exact le_min hs (hl x List.mem_cons_self)
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hl
  exact key _ _ (hb x List.mem_cons_self) hb

/-! ## The search -/

/-- The integers `-L, …, L`, in increasing order. -/
def intsUpTo (L : ℕ) : List ℤ := (List.range (2 * L + 1)).map fun t : ℕ => (t : ℤ) - L

/-- Needed to show that the rounded vectors form a candidate. -/
theorem mem_intsUpTo {L : ℕ} {k : ℤ} (h1 : -(L : ℤ) ≤ k) (h2 : k ≤ L) : k ∈ intsUpTo L := by
  refine List.mem_map.2 ⟨(k + L).toNat, List.mem_range.2 ?_, ?_⟩ <;> omega

/-- The list of choices at position `i` of a candidate, where `i` is the index of `(s, u)` under
`finProdFinEquiv`: `intsUpTo L` if `P s u`, else `[0]`. -/
def opts {r m : ℕ} (P : Fin r → Fin m → Bool) (L : ℕ) (i : Fin (r * m)) : List ℤ :=
  if P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 then intsUpTo L else [0]

/-- The entry `w_s u` of the vectors of a candidate `c`: the rational `c_i / N`, where `i` is the
index of `(s, u)` under `finProdFinEquiv` and `c_i = 0` when `i` is past the end of `c`. -/
def entry {r m : ℕ} (N : ℕ) (c : List ℤ) (s : Fin r) (u : Fin m) : ℚ :=
  (c.getD (finProdFinEquiv (s, u)).val 0 : ℚ) / N

/-- The residue `R u v = Vq u v - ∑ s, w_s u w_s v` of a candidate. -/
def resid {r m : ℕ} (Vq : Fin m → Fin m → ℚ) (N : ℕ) (c : List ℤ) (u v : Fin m) : ℚ :=
  Vq u v - ∑ s : Fin r, entry N c s u * entry N c s v

/-- The value of a candidate: the largest of `0` and the numbers
`∑_{v ≠ u} |R u v| - R u u` over `u`. -/
def certVal {m : ℕ} (r : ℕ) (Vq : Fin m → Fin m → ℚ) (N : ℕ) (c : List ℤ) : ℚ :=
  finMax m fun u => (∑ v, |if v = u then 0 else resid (r := r) Vq N c u v|) -
    resid (r := r) Vq N c u u

/-- The candidates for the grid of step `1 / N`: `sectionsFn` of the choices `opts P (B N)` at
the `r m` positions. -/
def cands {r m : ℕ} (P : Fin r → Fin m → Bool) (B N : ℕ) : List (List ℤ) :=
  sectionsFn (r * m) (opts P (B * N))

/-- The list of the values `certVal` of all candidates `cands P B N`, with `N = K (j + 1)`. -/
def candVals {r m : ℕ} (Vq : Fin m → Fin m → ℚ) (P : Fin r → Fin m → Bool) (B K j : ℕ) :
    List ℚ :=
  (cands P B (K * (j + 1))).map (certVal r Vq (K * (j + 1)))

/-- The least member of `candVals Vq P B K j` (`0` if that list is empty). -/
def approxVal {r m : ℕ} (Vq : Fin m → Fin m → ℚ) (P : Fin r → Fin m → Bool) (B K j : ℕ) : ℚ :=
  (candVals Vq P B K j).foldl min ((candVals Vq P B K j).headD 0)

/-! ## Polynomial time -/

section PolyTime
variable {α : Type*} [Enc α]

/-- A closure property of `PolyTime`, needed for `polyTime_certVal`. -/
theorem polyTime_finSum : ∀ {n : ℕ} {g : Fin n → α → ℚ}, (∀ i, PolyTime (g i)) →
    PolyTime fun a => ∑ i, g i a
  | 0, _, _ => (PolyTime.const' (0 : ℚ)).congr fun _ => by simp
  | n + 1, g, h => (PolyTime.rat_add (h 0) (polyTime_finSum fun i => h i.succ)).congr
      fun _ => Fin.sum_univ_succ _

/-- A closure property of `PolyTime`, needed for `polyTime_certVal`. -/
theorem polyTime_finMax : ∀ {n : ℕ} {g : Fin n → α → ℚ}, (∀ i, PolyTime (g i)) →
    PolyTime fun a => finMax n fun i => g i a
  | 0, _, _ => PolyTime.const' (0 : ℚ)
  | _ + 1, _, h => PolyTime.rat_max (h 0) (polyTime_finMax fun i => h i.succ)

/-- A closure property of `PolyTime`, needed for `polyTime_cands`. -/
theorem polyTime_sectionsFn : ∀ {n : ℕ} {o : Fin n → α → List ℤ}, (∀ i, PolyTime (o i)) →
    PolyTime fun a => sectionsFn n fun i => o i a
  | 0, _, _ => PolyTime.const' [[]]
  | n + 1, o, h => by
    have ih := polyTime_sectionsFn fun i => h i.succ
    exact PolyTime.flatMap (h 0) (PolyTime.map (f := fun (p : α × ℤ) l => p.2 :: l)
      (ih.comp' (PolyTime.fst PolyTime.id')) (by fun_prop))

/-- A closure property of `PolyTime`, needed for `polyTime_certVal`. -/
theorem polyTime_abs {x : α → ℚ} (hx : PolyTime x) : PolyTime fun a => |x a| :=
  (PolyTime.rat_max hx (PolyTime.rat_neg hx)).congr fun _ => abs_eq_max_neg

end PolyTime

/-- Part of `polyTime_approxVal`. -/
theorem polyTime_certVal {r m : ℕ} (Vq : Fin m → Fin m → ℚ) :
    PolyTime fun p : ℕ × List ℤ => certVal r Vq p.1 p.2 := by
  have hentry : ∀ (s : Fin r) (u : Fin m),
      PolyTime fun p : ℕ × List ℤ => entry p.1 p.2 s u := fun s u => by
    unfold entry; fun_prop
  have hres : ∀ u v : Fin m, PolyTime fun p : ℕ × List ℤ => resid (r := r) Vq p.1 p.2 u v :=
    fun u v => PolyTime.rat_sub (PolyTime.const' _)
      (polyTime_finSum fun s => PolyTime.rat_mul (hentry s u) (hentry s v))
  refine polyTime_finMax fun u => PolyTime.rat_sub (polyTime_finSum fun v => ?_) (hres u u)
  by_cases h : v = u
  · simp only [h, ite_true]; exact PolyTime.const' _
  · simp only [h, ite_false]; exact polyTime_abs (hres u v)

/-- Part of `polyTime_approxVal`. -/
theorem polyTime_intsUpTo (B K : ℕ) :
    PolyTime fun u : Unary => intsUpTo (B * (K * (u.val + 1))) := by
  have h1 : PolyTime fun u : Unary => Unary.mk (u.val + 1) :=
    PolyTime.mk_add (PolyTime.mk_val PolyTime.id') (PolyTime.const' _)
  have hL : PolyTime fun u : Unary => Unary.mk (2 * (B * (K * (u.val + 1))) + 1) :=
    PolyTime.mk_add (PolyTime.mk_mul (PolyTime.const' (Unary.mk 2))
      (PolyTime.mk_mul (PolyTime.const' (Unary.mk B)) (PolyTime.mk_mul
        (PolyTime.const' (Unary.mk K)) h1))) (PolyTime.const' (Unary.mk 1))
  have hsub : PolyTime fun p : Unary × ℕ => (p.2 : ℤ) - ((B * (K * (p.1.val + 1)) : ℕ) : ℤ) :=
    PolyTime.int_sub (PolyTime.intCast (PolyTime.snd PolyTime.id'))
      (PolyTime.intCast (PolyTime.mul (PolyTime.const' B) (PolyTime.mul (PolyTime.const' K)
        (PolyTime.add (PolyTime.val (PolyTime.fst PolyTime.id')) (PolyTime.const' 1)))))
  exact (PolyTime.map (f := fun (u : Unary) (t : ℕ) => (t : ℤ) - ((B * (K * (u.val + 1)) : ℕ) : ℤ))
    (PolyTime.range hL) hsub).congr fun u => by unfold intsUpTo; rfl

/-- Part of `polyTime_approxVal`. -/
theorem polyTime_cands {r m : ℕ} (P : Fin r → Fin m → Bool) (B K : ℕ) :
    PolyTime fun u : Unary => cands P B (K * (u.val + 1)) := by
  refine polyTime_sectionsFn fun i => ?_
  by_cases h : P (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  · exact (polyTime_intsUpTo B K).congr fun u => by simp only [opts, h, ite_true]
  · exact (PolyTime.const' [0]).congr fun u => by simp only [opts, h]; rfl

/-- The running time of the search in step 3 of the map of Theorem C (replaced). -/
theorem polyTime_approxVal {r m : ℕ} (Vq : Fin m → Fin m → ℚ) (P : Fin r → Fin m → Bool)
    (B K : ℕ) : PolyTime fun u : Unary => approxVal Vq P B K u.val := by
  have hN : PolyTime fun p : Unary × List ℤ => (K * (p.1.val + 1), p.2) :=
    PolyTime.pair (PolyTime.mul (PolyTime.const' K)
      (PolyTime.add (PolyTime.val (PolyTime.fst PolyTime.id')) (PolyTime.const' 1)))
      (PolyTime.snd PolyTime.id')
  have h1 := PolyTime.comp' (polyTime_certVal (r := r) Vq) hN
  have hc : PolyTime fun p : Unary × List ℤ => certVal r Vq (K * (p.1.val + 1)) p.2 :=
    h1.congr fun p => rfl
  have h2 := PolyTime.map (f := fun (u : Unary) c => certVal r Vq (K * (u.val + 1)) c)
      (polyTime_cands P B K) hc
  have hvals : PolyTime fun u : Unary => candVals Vq P B K u.val := h2.congr fun u => rfl
  have hmin : PolyTime fun p : Unary × ℚ × ℚ => min p.2.1 p.2.2 :=
    PolyTime.rat_min (PolyTime.fst (PolyTime.snd PolyTime.id'))
      (PolyTime.snd (PolyTime.snd PolyTime.id'))
  have hsz : ∀ (a : Unary) (s x : ℚ), size (min s x) ≤ size s + (Polynomial.X : Polynomial ℕ).eval
      (size a + size x) := by
    intro a s x
    rw [Polynomial.eval_X]
    rcases min_cases s x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have h3 := PolyTime.foldl (g := fun _ s x => min s x) hmin hvals
    (PolyTime.headD hvals (PolyTime.const' 0)) .X hsz
  exact h3.congr fun u => rfl
end Approx
end FactorWidthTwoPptChannelCompositions
