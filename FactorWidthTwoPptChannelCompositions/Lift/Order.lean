/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-! # Exponents and admissible sets from ordered tracks

Sections 2.5 and 2.7 of the written proof, for any points with a symmetric adjacency, a track
number below `6` for each point, an asymmetric relation `lt` that relates only points of one
track and relates any two distinct points of one track one way or the other, and a fibre map,
under (O1) and (O3) of Lemma 2.3 (`TrackData`). From these we define the forward pairs, the
exponents `expo` and the table `tab u v` (`1`, `0` or `-1` according as the least `expo u z`
over the `z` equal or adjacent to `v` is `1`, `0` or `-1`). We prove (O2) of Lemma 2.3, Lemma 2.4,
that `expo` takes values in `{-1, 0, 1}`, is antisymmetric and vanishes when `u = z` or `u, z`
are adjacent; that `tab u v ≤ expo u z` for each `z` equal or adjacent to `v`, with equality for
some such `z`; Lemma 2.6(c) (`tab u v = 1` when `lt u v` and the fibres of `u, v` differ); and
Lemma 2.7: if integers `q` satisfy `tab u v ≤ q u - q v` for all distinct `u, v` of a finite set
`S`, then `S` meets at most two fibres on each track and at most `12` fibres in all. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Lift

/-- Points with a symmetric adjacency `adj`, a track number `track u < 6`, an asymmetric relation
`lt` (relating only points of one track, and relating any two distinct points of one track one
way or the other) and a fibre map `fib`, such that no two adjacent points lie on one track
((O1) of Lemma 2.3) and, if `lt u v` with different fibres, `y` is adjacent to `u` and `z` to
`v` and `y, z` lie on one track, then `lt y z` ((O3) of Lemma 2.3). -/
structure TrackData (Ω ι : Type*) where
  /-- The adjacency. -/
  adj : Ω → Ω → Prop
  /-- The track of a point. -/
  track : Ω → ℕ
  /-- The order inside tracks. -/
  lt : Ω → Ω → Prop
  /-- The fibre map. -/
  fib : Ω → ι
  adj_symm : ∀ u v, adj u v → adj v u
  track_lt : ∀ u, track u < 6
  lt_track : ∀ u v, lt u v → track u = track v
  lt_asymm : ∀ u v, lt u v → ¬ lt v u
  lt_total : ∀ u v, track u = track v → u ≠ v → lt u v ∨ lt v u
  order1 : ∀ u v, adj u v → track u ≠ track v
  order3 : ∀ u v y z, lt u v → fib u ≠ fib v → adj u y → adj v z → track y = track z → lt y z

namespace TrackData

variable {Ω ι : Type*} (T : TrackData Ω ι)

/-- The pair `(u, z)` is forward (Section 2.5): `u ≠ z`, and some `v` with `lt u v` and a fibre
different from that of `u` is equal or adjacent to `z`. -/
def Fwd (u z : Ω) : Prop :=
  u ≠ z ∧ ∃ v, T.lt u v ∧ T.fib u ≠ T.fib v ∧ (z = v ∨ T.adj v z)

open Classical in
/-- The exponent `a_uz` (Section 2.5): `1` if `(u, z)` is forward, `-1` if `(z, u)` is forward,
and `0` otherwise. -/
noncomputable def expo (u z : Ω) : ℤ :=
  if T.Fwd u z then 1 else if T.Fwd z u then -1 else 0

open Classical in
/-- The table `h_uv` (Section 2.7): `1` if `expo u z = 1` for every `z` equal or adjacent to
`v`, else `0` if all these exponents are nonnegative, and `-1` otherwise. -/
noncomputable def tab (u v : Ω) : ℤ :=
  if ∀ z, (z = v ∨ T.adj z v) → T.expo u z = 1 then 1
  else if ∀ z, (z = v ∨ T.adj z v) → 0 ≤ T.expo u z then 0 else -1

variable {T}

/-- From (O1) of Lemma 2.3. -/
theorem not_adj_self (u : Ω) : ¬ T.adj u u := fun h => T.order1 u u h rfl

/-- Used for Lemmas 2.4 and 2.6(c) of the written proof. -/
theorem lt_irrefl (u : Ω) : ¬ T.lt u u := fun h => T.lt_asymm u u h h

/-- (O2) of Lemma 2.3, which follows from (O3). -/
theorem no_common {u v w : Ω} (hlt : T.lt u v) (hf : T.fib u ≠ T.fib v) (hu : T.adj u w)
    (hv : T.adj v w) : False :=
  lt_irrefl w (T.order3 u v w w hlt hf hu hv rfl)

/-- Lemma 2.4(i) of the written proof. -/
theorem fwd_not_mem {u z : Ω} (h : T.Fwd u z) : ¬ (z = u ∨ T.adj u z) := by
  obtain ⟨hne, v, hlt, hf, hz⟩ := h
  rintro (rfl | hadj)
  · exact hne rfl
  · rcases hz with rfl | hvz
    · exact T.order1 _ _ hadj (T.lt_track _ _ hlt)
    · exact no_common hlt hf hadj hvz

/-- Lemma 2.4(ii) of the written proof. -/
theorem not_fwd_fwd {u z : Ω} (h1 : T.Fwd u z) (h2 : T.Fwd z u) : False := by
  obtain ⟨-, v, hlt, hf, hz⟩ := h1
  obtain ⟨-, v', hlt', -, hu⟩ := h2
  rcases hz with rfl | hvz
  · rcases hu with rfl | hvu
    · exact T.lt_asymm _ _ hlt hlt'
    · exact T.order1 _ _ hvu ((T.lt_track _ _ hlt').symm.trans (T.lt_track _ _ hlt).symm)
  · rcases hu with rfl | hvu
    · exact T.order1 _ _ hvz ((T.lt_track _ _ hlt).symm.trans (T.lt_track _ _ hlt').symm)
    · exact T.lt_asymm _ _
        (T.order3 u v v' z hlt hf (T.adj_symm _ _ hvu) hvz (T.lt_track _ _ hlt').symm) hlt'

/-- Section 2.5 of the written proof: the values of the exponents. -/
theorem abs_expo_le (u z : Ω) : |T.expo u z| ≤ 1 := by
  unfold expo; split_ifs <;> norm_num

/-- Section 2.5 of the written proof (from Lemma 2.4(ii)). -/
theorem expo_anti (u z : Ω) : T.expo z u = -T.expo u z := by
  unfold expo
  by_cases h1 : T.Fwd u z
  · have h2 : ¬ T.Fwd z u := fun h2 => not_fwd_fwd h1 h2
    simp [h1, h2]
  · by_cases h2 : T.Fwd z u <;> simp [h1, h2]

/-- Section 2.5 of the written proof (from Lemma 2.4(i)). -/
theorem expo_eq_zero {u z : Ω} (h : u = z ∨ T.adj u z) : T.expo u z = 0 := by
  have h1 : ¬ T.Fwd u z := fun hf => fwd_not_mem hf (h.imp Eq.symm id)
  have h2 : ¬ T.Fwd z u := fun hf => fwd_not_mem hf (h.imp id (T.adj_symm _ _))
  simp [expo, h1, h2]

/-- The definition `h_uv = min {a_uz : z ∈ N[v]}` of Section 2.7 of the written proof. -/
theorem tab_le (u : Ω) {v z : Ω} (hz : z = v ∨ T.adj z v) : T.tab u v ≤ T.expo u z := by
  have habs := abs_le.mp (abs_expo_le (T := T) u z)
  unfold tab
  split_ifs with h1 h2
  · exact (h1 z hz).ge
  · exact h2 z hz
  · linarith [habs.1]

/-- The definition `h_uv = min {a_uz : z ∈ N[v]}` of Section 2.7 of the written proof. -/
theorem tab_attained (u v : Ω) : ∃ z, (z = v ∨ T.adj z v) ∧ T.expo u z = T.tab u v := by
  unfold tab
  split_ifs with h1 h2
  · exact ⟨v, Or.inl rfl, h1 v (Or.inl rfl)⟩
  · push Not at h1
    obtain ⟨z, hz, hz1⟩ := h1
    have habs := abs_le.mp (abs_expo_le (T := T) u z)
    exact ⟨z, hz, by have := h2 z hz; omega⟩
  · push Not at h2
    obtain ⟨z, hz, hz1⟩ := h2
    have habs := abs_le.mp (abs_expo_le (T := T) u z)
    exact ⟨z, hz, by omega⟩

/-- Lemma 2.6(b) of the written proof, the bound `h_uv ≥ -1`. -/
theorem neg_one_le_tab (u v : Ω) : -1 ≤ T.tab u v := by
  unfold tab; split_ifs <;> norm_num

/-- Lemma 2.6(c) of the written proof. -/
theorem tab_eq_one {u v : Ω} (hlt : T.lt u v) (hf : T.fib u ≠ T.fib v) : T.tab u v = 1 := by
  have key : ∀ z, (z = v ∨ T.adj z v) → T.expo u z = 1 := by
    intro z hz
    have hfw : T.Fwd u z := by
      refine ⟨?_, v, hlt, hf, hz.imp id (T.adj_symm _ _)⟩
      rintro rfl
      rcases hz with rfl | huv
      · exact lt_irrefl _ hlt
      · exact T.order1 _ _ huv (T.lt_track _ _ hlt)
    simp [expo, hfw]
  unfold tab
  exact ite_eq_left key

/-- Lemma 2.6(d) of the written proof, in the form used for Lemma 2.7. -/
theorem not_cycle {u v w : Ω} (q : Ω → ℤ) (huv : T.lt u v) (hvw : T.lt v w)
    (hf1 : T.fib u ≠ T.fib v) (hf2 : T.fib v ≠ T.fib w) (h1 : T.tab u v ≤ q u - q v)
    (h2 : T.tab v w ≤ q v - q w) (h3 : T.tab w u ≤ q w - q u) : False := by
  rw [tab_eq_one huv hf1] at h1
  rw [tab_eq_one hvw hf2] at h2
  have := neg_one_le_tab (T := T) w u
  omega

/-- Lemma 2.7 of the written proof, one track at a time. -/
theorem card_image_track_le [DecidableEq Ω] [DecidableEq ι] (S : Finset Ω) (q : Ω → ℤ)
    (hq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → T.tab u v ≤ q u - q v) (X : ℕ) :
    ((S.filter fun u => T.track u = X).image T.fib).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hc
  simp only [Finset.mem_image, Finset.mem_filter] at hi hj hk
  obtain ⟨x, ⟨hxS, hxX⟩, rfl⟩ := hi
  obtain ⟨y, ⟨hyS, hyX⟩, rfl⟩ := hj
  obtain ⟨w, ⟨hwS, hwX⟩, rfl⟩ := hk
  have ne_of {p r : Ω} (h : T.fib p ≠ T.fib r) : p ≠ r := fun e => h (e ▸ rfl)
  have cyc : ∀ p ∈ S, ∀ r ∈ S, ∀ s ∈ S, T.lt p r → T.lt r s → T.fib p ≠ T.fib r →
      T.fib r ≠ T.fib s → T.fib s ≠ T.fib p → False := by
    intro p hp r hr s hs hpr hrs h1 h2 h3
    exact not_cycle q hpr hrs h1 h2 (hq p hp r hr (ne_of h1)) (hq r hr s hs (ne_of h2))
      (hq s hs p hp (ne_of h3))
  rcases T.lt_total x y (hxX.trans hyX.symm) (ne_of hij) with hxy | hyx <;>
    rcases T.lt_total y w (hyX.trans hwX.symm) (ne_of hjk) with hyw | hwy <;>
    rcases T.lt_total x w (hxX.trans hwX.symm) (ne_of hik) with hxw | hwx
  · exact cyc x hxS y hyS w hwS hxy hyw hij hjk (Ne.symm hik)
  · exact cyc x hxS y hyS w hwS hxy hyw hij hjk (Ne.symm hik)
  · exact cyc x hxS w hwS y hyS hxw hwy hik (Ne.symm hjk) (Ne.symm hij)
  · exact cyc w hwS x hxS y hyS hwx hxy (Ne.symm hik) hij hjk
  · exact cyc y hyS x hxS w hwS hyx hxw (Ne.symm hij) hik (Ne.symm hjk)
  · exact cyc y hyS w hwS x hxS hyw hwx hjk (Ne.symm hik) hij
  · exact cyc w hwS y hyS x hxS hwy hyx (Ne.symm hjk) (Ne.symm hij) hik
  · exact cyc w hwS y hyS x hxS hwy hyx (Ne.symm hjk) (Ne.symm hij) hik

/-- Lemma 2.7 of the written proof. -/
theorem card_image_le [DecidableEq Ω] [DecidableEq ι] (S : Finset Ω) (q : Ω → ℤ)
    (hq : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → T.tab u v ≤ q u - q v) : (S.image T.fib).card ≤ 12 := by
  have hsub : S.image T.fib ⊆ (Finset.range 6).biUnion
      (fun X => (S.filter fun u => T.track u = X).image T.fib) := by
    intro i hi
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨T.track u, Finset.mem_range.mpr (T.track_lt u),
      Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩, rfl⟩⟩
  calc (S.image T.fib).card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ X ∈ Finset.range 6, ((S.filter fun u => T.track u = X).image T.fib).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _X ∈ Finset.range 6, 2 := Finset.sum_le_sum fun X _ => card_image_track_le S q hq X
    _ = 12 := by simp

end TrackData

end Lift
end FactorWidthTwoPptChannelCompositions
