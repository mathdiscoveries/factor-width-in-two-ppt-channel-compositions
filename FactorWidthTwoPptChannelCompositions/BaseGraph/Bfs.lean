/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FactorWidthTwoPptChannelCompositions.BaseGraph.TreeKernel
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card

/-! # Breadth-first trees in a graph of large girth

The graph part of Lemma 2.2 of the written proof, by a different route. Instead of the forest of
shortest paths between the points of `S`, we use a breadth-first tree of `G` rooted at a vertex
`r`: the parent `bfsPar G r v` of a vertex `v ≠ r` reachable from `r` is a neighbour of `v` one step
closer to `r`, and the depth is `G.dist r v`.

* `length_eq_of_isPath_of_girth`: if every cycle of `G` is longer than `N`, two paths with the
  same ends and total length at most `N` have the same length (their union has fewer than `N + 1`
  edges, so it is a forest, as in the proof of Lemma 2.2).
* `treeKernel_bfs_eq`: if every cycle is longer than `N`, the vertices `a` and `b` are reachable
  from `r`, and `2 (dist r a + dist r b) ≤ N`, the kernel of Lemma 2.1 on the breadth-first tree
  has entry `(-α)^(dist a b)` at `(a, b)`.
-/

@[expose] public section

namespace FactorWidthTwoPptChannelCompositions.BaseGraph

open SimpleGraph

variable {V : Type*}

/-- The forest step of the proof of Lemma 2.2: the union of the two paths has fewer edges than
the girth, so it is a forest, in which simple paths are unique. -/
theorem length_eq_of_isPath_of_girth {G : SimpleGraph V} {N : ℕ}
    (hg : ∀ x (c : G.Walk x x), c.IsCycle → N < c.length) {u v : V} {p q : G.Walk u v}
    (hp : p.IsPath) (hq : q.IsPath) (hN : p.length + q.length ≤ N) : p.length = q.length := by
  classical
  let E : Set (Sym2 V) := {e | e ∈ p.edges ∨ e ∈ q.edges}
  let F : SimpleGraph V := SimpleGraph.fromEdgeSet E
  have hFG : F ≤ G := by
    intro x y h
    rw [fromEdgeSet_adj] at h
    rcases h.1 with he | he
    · exact p.adj_of_mem_edges he
    · exact q.adj_of_mem_edges he
  have hEF : ∀ e, e ∈ p.edges ∨ e ∈ q.edges → e ∈ F.edgeSet := by
    intro e he
    rw [edgeSet_fromEdgeSet]
    refine ⟨he, ?_⟩
    rcases he with he | he
    · exact G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet he)
    · exact G.not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)
  have hF : F.IsAcyclic := by
    intro x c hc
    have h1 := hg x (c.mapLe hFG) (hc.mapLe hFG)
    rw [Walk.length_mapLe] at h1
    have hsub : c.edges.toFinset ⊆ (p.edges ++ q.edges).toFinset := by
      intro e he
      rw [List.mem_toFinset] at he ⊢
      have := c.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at this
      exact List.mem_append.mpr this.1
    have h2 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hc.edges_nodup, Walk.length_edges] at h2
    have h3 := List.toFinset_card_le (p.edges ++ q.edges)
    rw [List.length_append, Walk.length_edges, Walk.length_edges] at h3
    omega
  have h := (hF.subsingleton_path u v).elim
    ⟨p.transfer F fun e he => hEF e (Or.inl he), hp.transfer _⟩
    ⟨q.transfer F fun e he => hEF e (Or.inr he), hq.transfer _⟩
  have := congrArg (fun P : F.Path u v => P.1.length) h
  simpa using this

variable (G : SimpleGraph V)

/-- Needed to define the breadth-first tree that replaces the forest `F` of the proof of
Lemma 2.2. -/
lemma exists_bfsParent {r v : V} (h : G.Reachable r v) (hv : v ≠ r) :
    ∃ u, G.Adj u v ∧ G.dist r u + 1 = G.dist r v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hpos := h.pos_dist_of_ne (Ne.symm hv)
  have hnil : ¬ p.Nil := fun hn => hv hn.eq.symm
  have hadj := p.adj_penultimate hnil
  refine ⟨p.penultimate, hadj, ?_⟩
  have hl : p.dropLast.length + 1 = p.length := by
    have := congrArg Walk.length (p.concat_dropLast hadj)
    rw [Walk.length_concat] at this
    exact this
  have h1 := G.dist_le p.dropLast
  have h2 : G.dist r v ≤ G.dist r p.penultimate + G.dist p.penultimate v :=
    hadj.reachable.dist_triangle_right r
  rw [dist_eq_one_iff_adj.mpr hadj] at h2
  omega

open Classical in
/-- The parent map of a breadth-first tree of `G` rooted at `r`: for `v ≠ r` reachable from `r`, a
chosen neighbour `u` of `v` with `dist r u + 1 = dist r v`; every other vertex is its own
parent. -/
noncomputable def bfsPar (r : V) (v : V) : V :=
  if h : G.Reachable r v ∧ v ≠ r then Classical.choose (exists_bfsParent G h.1 h.2) else v

/-- The breadth-first tree is a rooted forest in the sense of Lemma 2.1 (proof of
Lemma 2.2). -/
lemma bfsPar_spec {r v : V} (hv : 0 < G.dist r v) :
    G.Adj (bfsPar G r v) v ∧ G.dist r (bfsPar G r v) + 1 = G.dist r v := by
  have h : G.Reachable r v ∧ v ≠ r := by
    have := dist_ne_zero_iff_ne_and_reachable.mp hv.ne'
    exact ⟨this.2, this.1.symm⟩
  simp only [bfsPar, h, true_and, ne_eq, not_false_eq_true, ↓reduceDIte]
  exact Classical.choose_spec (exists_bfsParent G h.1 h.2)

/-- Used to build the tree path between two vertices of the breadth-first tree (proof of
Lemma 2.2). -/
lemma exists_upWalk {par : V → V} {dep : V → ℕ} (hadj : ∀ v, 0 < dep v → G.Adj v (par v))
    (hpar : ∀ v, 0 < dep v → dep (par v) + 1 = dep v) :
    ∀ (k : ℕ) (v x : V), k ≤ dep v → par^[k] v = x →
      ∃ w : G.Walk v x, w.IsPath ∧ w.length = k ∧ ∀ y ∈ w.support, ∃ l ≤ k, par^[l] v = y := by
  intro k
  induction k with
  | zero =>
    rintro v x - rfl
    exact ⟨Walk.nil, Walk.IsPath.nil, rfl, fun y hy => ⟨0, le_rfl, by simp at hy; simp [hy]⟩⟩
  | succ k ih =>
    intro v x hk hx
    have h1 := hpar v (by omega)
    obtain ⟨w, hw, hl, hs⟩ := ih (par v) x (by omega)
      (by rw [← Function.iterate_succ_apply]; exact hx)
    refine ⟨Walk.cons (hadj v (by omega)) w, ?_, by simp [hl], ?_⟩
    · rw [Walk.cons_isPath_iff]
      refine ⟨hw, fun hv => ?_⟩
      obtain ⟨l, hl', he⟩ := hs v hv
      have := dep_iterate hpar l (par v) (by omega)
      rw [he] at this
      omega
    · intro y hy
      rw [Walk.support_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨0, by omega, rfl⟩
      · obtain ⟨l, hl', rfl⟩ := hs y hy
        exact ⟨l + 1, by omega, by rw [Function.iterate_succ_apply]⟩

/-- Bookkeeping for the tree path in `treeKernel_bfs_eq`. -/
lemma support_eq_cons_tail {u v : V} (p : G.Walk u v) : p.support = u :: p.support.tail := by
  cases p <;> rfl

/-- The step `dist_F(a, b) = dist_G(a, b)` of the proof of Lemma 2.2, with the breadth-first tree
in place of `F`, read on the kernel of Lemma 2.1. -/
theorem treeKernel_bfs_eq [Fintype V] [DecidableEq V] {N : ℕ}
    (hg : ∀ x (c : G.Walk x x), c.IsCycle → N < c.length) (α : ℝ) {r a b : V}
    (ha : G.Reachable r a) (hb : G.Reachable r b) (hN : 2 * (G.dist r a + G.dist r b) ≤ N) :
    treeKernel α (bfsPar G r) (G.dist r) a b = (-α) ^ G.dist a b := by
  classical
  set par := bfsPar G r with hpardef
  set dep := G.dist r with hdepdef
  have hpar : ∀ v, 0 < dep v → dep (par v) + 1 = dep v := fun v hv => (bfsPar_spec G hv).2
  have hadj : ∀ v, 0 < dep v → G.Adj v (par v) := fun v hv => (bfsPar_spec G hv).1.symm
  have hroot : ∀ v, G.Reachable r v → par^[dep v] v = r := by
    intro v hv
    obtain ⟨w, -, -, -⟩ := exists_upWalk G hadj hpar (dep v) v _ le_rfl rfl
    have e : G.dist r (par^[dep v] v) + dep v = dep v := dep_iterate hpar (dep v) v le_rfl
    have hr : G.Reachable r (par^[dep v] v) := hv.trans ⟨w⟩
    exact ((hr.dist_eq_zero_iff).mp (by omega)).symm
  have hQ : ∃ i, i ≤ dep a ∧ ∃ j ≤ dep b, par^[i] a = par^[j] b :=
    ⟨dep a, le_rfl, dep b, le_rfl, by rw [hroot a ha, hroot b hb]⟩
  obtain ⟨hi, j, hj, hm⟩ := Nat.find_spec hQ
  set i := Nat.find hQ with hidef
  have hdeep : 0 < i → 0 < j → par^[i - 1] a ≠ par^[j - 1] b := by
    intro hi0 hj0 heq
    exact Nat.find_min hQ (show i - 1 < i by omega) ⟨by omega, j - 1, by omega, heq⟩
  rw [treeKernel_eq hpar α hi hj hm hdeep]
  congr 1
  obtain ⟨w1, hw1, hl1, hs1⟩ := exists_upWalk G hadj hpar i a (par^[i] a) hi rfl
  obtain ⟨w2, hw2, hl2, hs2⟩ := exists_upWalk G hadj hpar j b (par^[i] a) hj hm.symm
  have ea := dep_iterate hpar i a hi
  have eb := dep_iterate hpar j b hj
  rw [← hm] at eb
  have hP : (w1.append w2.reverse).IsPath := by
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    have hn2 := hw2.reverse.support_nodup
    rw [support_eq_cons_tail G w2.reverse, List.nodup_cons] at hn2
    refine ⟨hw1.support_nodup, hn2.2, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hy' : x ∈ w2.support := by
      have := List.mem_of_mem_tail hy
      rwa [Walk.support_reverse, List.mem_reverse] at this
    obtain ⟨l', hl', rfl⟩ := hs1 x hx
    obtain ⟨l, hl, hle⟩ := hs2 _ hy'
    have hlj : l ≠ j := by
      rintro rfl
      exact hn2.1 (by convert hy using 1; exact hm.trans hle)
    have e1 := dep_iterate hpar l' a (by omega)
    have e2 := dep_iterate hpar l b (by omega)
    rw [← hle] at e1
    refine hdeep (by omega) (by omega) ?_
    have h1 : par^[i - 1] a = par^[i - 1 - l'] (par^[l'] a) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    have h2 : par^[j - 1] b = par^[j - 1 - l] (par^[l] b) := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    rw [h1, h2, hle]
    congr 1
    omega
  have hreach : G.Reachable a b := ha.symm.trans hb
  obtain ⟨g, hgl⟩ := hreach.exists_walk_length_eq_dist
  have hgp := g.isPath_of_length_eq_dist hgl
  have hlen : (w1.append w2.reverse).length = i + j := by
    rw [Walk.length_append, Walk.length_reverse, hl1, hl2]
  have hd := G.dist_le (w1.append w2.reverse)
  have := length_eq_of_isPath_of_girth hg hP hgp (by omega)
  omega

end FactorWidthTwoPptChannelCompositions.BaseGraph
