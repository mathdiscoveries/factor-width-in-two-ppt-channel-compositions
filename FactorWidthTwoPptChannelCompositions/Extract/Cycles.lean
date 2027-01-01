/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.Seed.Data
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith

/-! # Difference constraints

Lemma 1.6 of the written proof. For a finite set `S` and integers `h i j`, there are integers
`q i` with `h i j ≤ q i - q j` for all distinct `i, j ∈ S` if and only if every simple directed
cycle `i₁ → … → i_l → i₁` in `S` with `l ≥ 2` has `h`-sum at most `0`. A simple cycle is a
duplicate-free list `c` of elements of `S` of length at least `2`, and its `h`-sum is
`cycleSum h c`. The corollary `admissible_iff_cycles` is the description of admissible sets in
Section 2.7. -/
@[expose] public section
namespace FactorWidthTwoPptChannelCompositions
namespace Extract

variable {α : Type*}

/-- The `h`-sum `h i₁ i₂ + h i₂ i₃ + … + h i_{l-1} i_l` of a path `[i₁, …, i_l]` (`0` for paths
with fewer than two vertices). -/
def pathSum (h : α → α → ℤ) : List α → ℤ
  | [] => 0
  | [_] => 0
  | a :: b :: l => h a b + pathSum h (b :: l)

/-- The `h`-sum of the closed walk `i₁ → i₂ → … → i_l → i₁` of a list `c = [i₁, …, i_l]`: the
path sum of `c` followed by its first element. -/
def cycleSum (h : α → α → ℤ) (c : List α) : ℤ := pathSum h (c ++ c.take 1)

/-- Path sums in the proof of Lemma 1.6. -/
@[simp] theorem pathSum_nil (h : α → α → ℤ) : pathSum h [] = 0 := rfl

/-- Path sums in the proof of Lemma 1.6. -/
@[simp] theorem pathSum_singleton (h : α → α → ℤ) (a : α) : pathSum h [a] = 0 := rfl

/-- Path sums in the proof of Lemma 1.6. -/
@[simp] theorem pathSum_cons_cons (h : α → α → ℤ) (a b : α) (l : List α) :
    pathSum h (a :: b :: l) = h a b + pathSum h (b :: l) := rfl

/-- Splitting a path at a vertex, as in the proof of Lemma 1.6. -/
theorem pathSum_append_cons (h : α → α → ℤ) (l₁ : List α) (a : α) (l₂ : List α) :
    pathSum h (l₁ ++ a :: l₂) = pathSum h (l₁ ++ [a]) + pathSum h (a :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons x l₁ ih =>
    cases l₁ with
    | nil => simp
    | cons y l₁' =>
      simp only [List.cons_append, pathSum_cons_cons] at ih ⊢
      rw [ih]; ring

/-- Summing the constraints along a path, for the "only if" part of Lemma 1.6. -/
theorem pathSum_le_of_potential [DecidableEq α] (S : Finset α) (h : α → α → ℤ) (q : α → ℤ)
    (hq : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → h i j ≤ q i - q j) (e : α) (he : e ∈ S) :
    ∀ (rest : List α) (x : α), (x :: rest).Nodup → (∀ y ∈ x :: rest, y ∈ S) → e ∉ rest →
      (rest = [] → x ≠ e) → pathSum h (x :: rest ++ [e]) ≤ q x - q e := by
  intro rest
  induction rest with
  | nil =>
    intro x _ hS _ hxe
    simpa using hq x (hS x (by simp)) e he (hxe rfl)
  | cons y rest ih =>
    intro x hnd hS her _
    have hxy : x ≠ y := by
      intro hxy; subst hxy; simp at hnd
    have hye : y ≠ e := by intro hye; subst hye; simp at her
    have h1 := hq x (hS x (by simp)) y (hS y (by simp)) hxy
    have h2 := ih y (List.nodup_cons.1 hnd).2 (fun z hz => hS z (List.mem_cons_of_mem _ hz))
      (fun hz => her (List.mem_cons_of_mem _ hz)) (fun _ => hye)
    simp only [List.cons_append, pathSum_cons_cons] at h2 ⊢
    linarith

/-- The finite set of duplicate-free lists of elements of `S` (the simple paths in `S`). -/
noncomputable def simplePaths [DecidableEq α] (S : Finset α) : Finset (List α) :=
  S.powerset.biUnion fun T => (Multiset.lists T.val).toFinset

/-- The simple paths over which the maximum `q i` is taken in the proof of Lemma 1.6. -/
theorem mem_simplePaths [DecidableEq α] (S : Finset α) (l : List α) :
    l ∈ simplePaths S ↔ l.Nodup ∧ ∀ x ∈ l, x ∈ S := by
  simp only [simplePaths, Finset.mem_biUnion, Finset.mem_powerset, Multiset.mem_toFinset,
    Multiset.mem_lists_iff]
  constructor
  · rintro ⟨T, hT, hl⟩
    have hnd : (l : Multiset α).Nodup := by rw [← Multiset.quot_mk_to_coe, ← hl]; exact T.nodup
    refine ⟨Multiset.coe_nodup.1 hnd, fun x hx => hT ?_⟩
    have : x ∈ (l : Multiset α) := Multiset.mem_coe.2 hx
    rw [← Multiset.quot_mk_to_coe, ← hl] at this
    exact this
  · rintro ⟨hnd, hS⟩
    refine ⟨l.toFinset, fun x hx => hS x (List.mem_toFinset.1 hx), ?_⟩
    rw [List.toFinset_val, hnd.dedup]
    rfl

/-- Lemma 1.6 of the written proof. -/
theorem exists_potential_iff_cycles [DecidableEq α] (S : Finset α) (h : α → α → ℤ) :
    (∃ q : α → ℤ, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → h i j ≤ q i - q j) ↔
      ∀ c : List α, c.Nodup → 2 ≤ c.length → (∀ x ∈ c, x ∈ S) → cycleSum h c ≤ 0 := by
  constructor
  · rintro ⟨q, hq⟩ c hnd hlen hS
    match c, hnd, hlen, hS with
    | a :: l, hnd, hlen, hS =>
      have hl : l ≠ [] := by rintro rfl; simp at hlen
      have := pathSum_le_of_potential S h q hq a (hS a (by simp)) l a hnd hS
        (List.nodup_cons.1 hnd).1 (fun h' => absurd h' hl)
      simpa [cycleSum] using this
  · intro hcyc
    -- `q i` is the largest `h`-sum of a simple path starting at `i`
    have hbest : ∀ i ∈ S, ∃ π ∈ (simplePaths S).filter (fun l => l.head? = some i),
        ∀ π' ∈ (simplePaths S).filter (fun l => l.head? = some i), pathSum h π' ≤ pathSum h π := by
      intro i hi
      refine Finset.exists_max_image _ _ ⟨[i], ?_⟩
      simp [mem_simplePaths, hi]
    choose! best hbestmem hbestmax using hbest
    refine ⟨fun i => pathSum h (best i), fun i hi j hj hij => ?_⟩
    have hmax : ∀ k ∈ S, ∀ π : List α, π.Nodup → (∀ x ∈ π, x ∈ S) → π.head? = some k →
        pathSum h π ≤ pathSum h (best k) := by
      intro k hk π hnd hS hhead
      exact hbestmax k hk π (Finset.mem_filter.2 ⟨(mem_simplePaths S π).2 ⟨hnd, hS⟩, hhead⟩)
    obtain ⟨hmem, hhead⟩ := Finset.mem_filter.1 (hbestmem j hj)
    obtain ⟨hnd, hS⟩ := (mem_simplePaths S _).1 hmem
    show h i j ≤ pathSum h (best i) - pathSum h (best j)
    obtain ⟨π', hπ⟩ : ∃ π', best j = j :: π' := by
      cases hb : best j with
      | nil => rw [hb] at hhead; simp at hhead
      | cons a π' =>
        rw [hb] at hhead
        simp only [List.head?_cons, Option.some.injEq] at hhead
        exact ⟨π', by rw [hhead]⟩
    rw [hπ] at hnd hS ⊢
    by_cases hiπ : i ∈ π'
    · -- the path passes through `i`: a cycle `i → j → … → i`
      obtain ⟨s, t, hst⟩ := List.append_of_mem hiπ
      subst hst
      have hsplit : pathSum h (j :: (s ++ i :: t)) =
          pathSum h (j :: s ++ [i]) + pathSum h (i :: t) := by
        rw [← List.cons_append, pathSum_append_cons]
      have hnd' : (j :: s ++ [i] ++ t).Nodup := by
        simpa [List.append_assoc] using hnd
      have hc := hcyc (j :: s ++ [i]) (List.Nodup.of_append_left hnd') (by simp)
        (fun x hx => hS x (by simp only [List.cons_append, List.mem_cons, List.mem_append,
          List.not_mem_nil] at hx ⊢; tauto))
      have hcs : cycleSum h (j :: s ++ [i]) = pathSum h (j :: s ++ [i]) + h i j := by
        simp only [cycleSum, List.cons_append, List.take_succ_cons, List.take_zero]
        rw [show j :: (s ++ [i] ++ [j]) = (j :: s) ++ i :: [j] by simp, pathSum_append_cons]
        simp
      have h2 := hmax i hi (i :: t) (List.Nodup.of_append_right (l₁ := j :: s) hnd)
        (fun x hx => hS x (by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto))
        (by simp)
      rw [hsplit]
      linarith
    · -- `i` followed by the best path from `j` is a simple path from `i`
      have h1 := hmax i hi (i :: j :: π') (List.nodup_cons.2 ⟨by simp [hij, hiπ], hnd⟩)
        (fun x hx => by
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hi
          · exact hS x hx) (by simp)
      simp only [pathSum_cons_cons] at h1
      have : pathSum h (j :: π') = pathSum h (best j) := by rw [hπ]
      linarith

/-- Section 2.7 of the written proof: Lemma 1.6 for admissible sets. -/
theorem admissible_iff_cycles {m : ℕ} (h : Fin m → Fin m → ℤ) (S : Set (Fin m)) :
    Admissible h S ↔
      ∀ c : List (Fin m), c.Nodup → 2 ≤ c.length → (∀ x ∈ c, x ∈ S) → cycleSum h c ≤ 0 := by
  classical
  have e := exists_potential_iff_cycles (Finset.univ.filter (· ∈ S)) h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at e
  exact e

end Extract
end FactorWidthTwoPptChannelCompositions
