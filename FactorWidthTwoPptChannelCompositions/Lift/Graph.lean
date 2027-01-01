/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Lift.Order
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

/-! # The six-track lift

Section 2.4 and Lemma 2.3 of the written proof, for `n₀` roots, `h` binary digits and any type
`Ed` of oriented edges with ends `src e`, `tgt e : Fin n₀`. The points are the roots and, for each
edge `e`, the points `a e i` (`i ≤ h`), `b e i`, `c e i` (`i < h`) and `f e`, joined along the
path `root (src e) – a e 0 – b e 0 – c e 0 – a e 1 – … – c e (h-1) – a e h – f e – root (tgt e)`.
The lists `ℓ_j` of the written proof are replaced by explicit lexicographic keys (`key`): on
each of the six tracks `R, A, B₀, B₁, C, F` the points are ordered by their keys, which for the
points of stage `i` of an edge `e` are `(i, tgt e mod 2^j, src e, tgt e)` with `j = i` or
`j = i + 1`. The fibre map sends the points of `e` other than `f e` to
`src e`, and `f e` to `tgt e`.

We prove that this is a `TrackData` when the edges are determined by their two ends and all
targets are below `2 ^ h` (`trackData`): no edge joins two points of one track ((O1),
`order1`), and if `u < v` on a track lie in different fibres, `y` is adjacent to `u`, `z` to
`v`, and `y, z` lie on one track, then `y < z` ((O3), `order3`). -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift

universe u

/-- The points of the lifted graph (Section 2.4) for `n₀` roots, `h` binary digits and a type
`Ed` of oriented edges: a root `root v` for each `v : Fin n₀`, and for each edge `e` the points
`a e i` (`i ≤ h`, the point `a_e^{i+1}`), `b e i` and `c e i` (`i < h`, the points `b_e^{i+1}`,
`c_e^{i+1}`), and `f e`. -/
inductive Pt (n₀ h : ℕ) (Ed : Type u) : Type u where
  | root (v : Fin n₀)
  | a (e : Ed) (i : ℕ) (hi : i ≤ h)
  | b (e : Ed) (i : ℕ) (hi : i < h)
  | c (e : Ed) (i : ℕ) (hi : i < h)
  | f (e : Ed)

namespace Pt

variable {n₀ h : ℕ} {Ed : Type u}

/-- The bijection between the points of the lift and
`Fin n₀ ⊕ (Ed × Fin (h + 1)) ⊕ (Ed × Fin h) ⊕ (Ed × Fin h) ⊕ Ed`, sending the roots, the `a`, `b`,
`c` and `f` points to the five summands in this order. -/
def equivSum : Pt n₀ h Ed ≃ Fin n₀ ⊕ (Ed × Fin (h + 1)) ⊕ (Ed × Fin h) ⊕ (Ed × Fin h) ⊕ Ed where
  toFun
    | .root v => .inl v
    | .a e i hi => .inr (.inl (e, ⟨i, by omega⟩))
    | .b e i hi => .inr (.inr (.inl (e, ⟨i, hi⟩)))
    | .c e i hi => .inr (.inr (.inr (.inl (e, ⟨i, hi⟩))))
    | .f e => .inr (.inr (.inr (.inr e)))
  invFun
    | .inl v => .root v
    | .inr (.inl (e, i)) => .a e i (by omega)
    | .inr (.inr (.inl (e, i))) => .b e i i.isLt
    | .inr (.inr (.inr (.inl (e, i)))) => .c e i i.isLt
    | .inr (.inr (.inr (.inr e))) => .f e
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with v | ⟨e, i⟩ | ⟨e, i⟩ | ⟨e, i⟩ | e <;> rfl

instance [Fintype Ed] : Fintype (Pt n₀ h Ed) := Fintype.ofEquiv _ equivSum.symm

variable (src tgt : Ed → Fin n₀)

/-- One step along the path of an edge `e` (Section 2.4), from `r_{s(e)}` towards `r_{τ(e)}`:
`root (src e) → a e 0`, `a e i → b e i`, `b e i → c e i`, `c e i → a e (i + 1)`,
`a e h → f e` and `f e → root (tgt e)`. -/
def step : Pt n₀ h Ed → Pt n₀ h Ed → Prop
  | .root v, .a e i _ => i = 0 ∧ src e = v
  | .a e i _, .b e' j _ => e = e' ∧ i = j
  | .b e i _, .c e' j _ => e = e' ∧ i = j
  | .c e i _, .a e' j _ => e = e' ∧ j = i + 1
  | .a e i _, .f e' => e = e' ∧ i = h
  | .f e, .root v => tgt e = v
  | _, _ => False

/-- Adjacency in the lifted graph: a step in either direction. -/
def adj (x y : Pt n₀ h Ed) : Prop := step src tgt x y ∨ step src tgt y x

/-- The track of a point (Section 2.4): `0` for the roots (`R`), `1` for the `a` points (`A`),
`2 + β` for `b e i` with `β` the binary digit of `tgt e` of value `2 ^ i` (`B_β`), `4` for the
`c` points (`C`) and `5` for the `f` points (`F`). -/
def track : Pt n₀ h Ed → ℕ
  | .root _ => 0
  | .a _ _ _ => 1
  | .b e i _ => 2 + (tgt e : ℕ) / 2 ^ i % 2
  | .c _ _ _ => 4
  | .f _ => 5

/-- The position key of a point on its track, compared lexicographically: `(v, 0, 0, 0)` for
`root v`; `(i, tgt e mod 2^i, src e, tgt e)` for `a e i` and `b e i`;
`(i, tgt e mod 2^(i+1), src e, tgt e)` for `c e i`; and `(0, tgt e, src e, tgt e)` for `f e`. -/
def key : Pt n₀ h Ed → ℕ × ℕ × ℕ × ℕ
  | .root v => ((v : ℕ), 0, 0, 0)
  | .a e i _ => (i, (tgt e : ℕ) % 2 ^ i, (src e : ℕ), (tgt e : ℕ))
  | .b e i _ => (i, (tgt e : ℕ) % 2 ^ i, (src e : ℕ), (tgt e : ℕ))
  | .c e i _ => (i, (tgt e : ℕ) % 2 ^ (i + 1), (src e : ℕ), (tgt e : ℕ))
  | .f e => (0, (tgt e : ℕ), (src e : ℕ), (tgt e : ℕ))

/-- The fibre map `π` (Section 2.4): `root v ↦ v`, `f e ↦ tgt e`, and `src e` on the `a`, `b`
and `c` points of `e`. -/
def fib : Pt n₀ h Ed → Fin n₀
  | .root v => v
  | .a e _ _ => src e
  | .b e _ _ => src e
  | .c e _ _ => src e
  | .f e => tgt e

end Pt

/-- The strict lexicographic order on `ℕ × ℕ × ℕ × ℕ`, written out componentwise. -/
def KeyLt (x y : ℕ × ℕ × ℕ × ℕ) : Prop :=
  x.1 < y.1 ∨ (x.1 = y.1 ∧ (x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧
    (x.2.2.1 < y.2.2.1 ∨ (x.2.2.1 = y.2.2.1 ∧ x.2.2.2 < y.2.2.2)))))

namespace Pt

variable {n₀ h : ℕ} {Ed : Type u} (src tgt : Ed → Fin n₀)

/-- The order on the tracks: `lt x y` when `x` and `y` lie on one track and the key of `x` is
lexicographically smaller than that of `y`. -/
def lt (x y : Pt n₀ h Ed) : Prop :=
  track tgt x = track tgt y ∧ KeyLt (key src tgt x) (key src tgt y)

/-- The matching between `B_β` and `C` in the proof of (O3) of Lemma 2.3. -/
theorem keyLt_succ_iff (i j t t' s s' : ℕ) (hb : t / 2 ^ i % 2 = t' / 2 ^ j % 2) :
    (i < j ∨ i = j ∧ (t % 2 ^ (i + 1) < t' % 2 ^ (j + 1) ∨ t % 2 ^ (i + 1) = t' % 2 ^ (j + 1) ∧
      (s < s' ∨ s = s' ∧ t < t'))) ↔
    (i < j ∨ i = j ∧ (t % 2 ^ i < t' % 2 ^ j ∨ t % 2 ^ i = t' % 2 ^ j ∧
      (s < s' ∨ s = s' ∧ t < t'))) := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
  constructor
  · rintro (hij | ⟨rfl, hk⟩)
    · exact Or.inl hij
    · rw [hb] at hk; omega
  · rintro (hij | ⟨rfl, hk⟩)
    · exact Or.inl hij
    · rw [hb]; omega

/-- (O3) of Lemma 2.3 of the written proof. -/
theorem order3 (htgt : ∀ e, (tgt e : ℕ) < 2 ^ h) (u v y z : Pt n₀ h Ed)
    (huv : lt src tgt u v) (hf : fib src tgt u ≠ fib src tgt v) (huy : adj src tgt u y)
    (hvz : adj src tgt v z) (hyz : track tgt y = track tgt z) : lt src tgt y z := by
  obtain ⟨htr, hk⟩ := huv
  refine ⟨hyz, ?_⟩
  rw [Ne, Fin.ext_iff] at hf
  have hm : ∀ e, (tgt e : ℕ) % 2 ^ h = tgt e := fun e => Nat.mod_eq_of_lt (htgt e)
  cases u <;> cases v <;> simp only [track] at htr <;> (try omega) <;>
    cases y <;> cases z <;>
    simp only [adj, step, track, key, KeyLt, fib, false_or, or_false] at huy hvz hyz hk hf ⊢ <;>
    (try casesm* _ ∧ _) <;> subst_vars <;>
    (try simp only [pow_zero, Nat.mod_one, hm, true_and, lt_self_iff_false, false_or] at *) <;>
    (try omega)
  · exact (keyLt_succ_iff _ _ _ _ _ _ (by omega)).mpr hk
  · exact (keyLt_succ_iff _ _ _ _ _ _ (by omega)).mp hk

/-- The lifted graph is undirected (Section 2.4). -/
theorem adj_symm (x y : Pt n₀ h Ed) (hxy : adj src tgt x y) : adj src tgt y x := hxy.symm

/-- There are six tracks (Section 2.4). -/
theorem track_lt (x : Pt n₀ h Ed) : track tgt x < 6 := by
  cases x <;> simp only [track] <;> omega

/-- (O1) of Lemma 2.3. -/
theorem order1 (x y : Pt n₀ h Ed) (hxy : adj src tgt x y) : track tgt x ≠ track tgt y := by
  cases x <;> cases y <;> simp only [adj, step, track, or_self, false_or, or_false] at hxy ⊢ <;>
    omega

/-- The order on a track is asymmetric (Section 2.4). -/
theorem lt_asymm (x y : Pt n₀ h Ed) (hxy : lt src tgt x y) : ¬ lt src tgt y x := by
  rintro ⟨-, h2⟩
  obtain ⟨-, h1⟩ := hxy
  simp only [KeyLt] at h1 h2
  omega

/-- Each track is linearly ordered (Section 2.4); used for `lt_total`. -/
theorem eq_of_key (hinj : ∀ e e', src e = src e' → tgt e = tgt e' → e = e')
    (x y : Pt n₀ h Ed) (htr : track tgt x = track tgt y) (hk : key src tgt x = key src tgt y) :
    x = y := by
  cases x <;> cases y <;> simp only [track, key, Prod.mk.injEq] at htr hk <;> (try omega)
  · rw [Fin.ext_iff.mpr hk.1]
  all_goals
    obtain ⟨hs, ht⟩ := And.intro (Fin.ext hk.2.2.1) (Fin.ext hk.2.2.2)
    cases hinj _ _ hs ht
    first
      | rfl
      | (congr 1; exact hk.1)

/-- Each track is linearly ordered (Section 2.4). -/
theorem lt_total (hinj : ∀ e e', src e = src e' → tgt e = tgt e' → e = e')
    (x y : Pt n₀ h Ed) (htr : track tgt x = track tgt y) (hne : x ≠ y) :
    lt src tgt x y ∨ lt src tgt y x := by
  have hk : key src tgt x ≠ key src tgt y := fun hk => hne (eq_of_key src tgt hinj x y htr hk)
  unfold lt
  rw [htr]
  generalize key src tgt x = k1 at hk ⊢
  generalize key src tgt y = k2 at hk ⊢
  obtain ⟨p, q, r, s⟩ := k1
  obtain ⟨p', q', r', s'⟩ := k2
  simp only [KeyLt, ne_eq, Prod.mk.injEq, true_and] at hk ⊢
  omega

/-- The six-track lift with its adjacency `adj`, tracks `track`, order `lt` and fibres `fib`,
as ordered tracks satisfying (O1) and (O3) of Lemma 2.3. -/
def trackData (hinj : ∀ e e', src e = src e' → tgt e = tgt e' → e = e')
    (htgt : ∀ e, (tgt e : ℕ) < 2 ^ h) : TrackData (Pt n₀ h Ed) (Fin n₀) where
  adj := adj src tgt
  track := track tgt
  lt := lt src tgt
  fib := fib src tgt
  adj_symm := adj_symm src tgt
  track_lt := track_lt tgt
  lt_track _ _ hxy := hxy.1
  lt_asymm := lt_asymm src tgt
  lt_total := lt_total src tgt hinj
  order1 := order1 src tgt
  order3 := order3 src tgt htgt

end Pt

end Lift
end FactorWidthTwoPptChannelCompositions
