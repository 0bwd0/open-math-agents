import FormalConjectures.ErdosProblems.«64»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

-- Reduction Erdos64.erdos_64.R6 of Erdős Problem 64
-- Credit: @jordanbgeach
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Reduce to connected non-bipartite graphs without a 4-cycle in which suitable pairs of
vertices are joined by a simple path of length 2^k with k at least 2, on top of the
cubic / mixed split of R1.

The new ingredient is vertex identification.  Take distinct vertices x and y whose common
neighbours all have degree at least four (in particular any pair with no common neighbour)
and suppose there is no simple x-y path of length 2^k with k at least 2.  If x and y have
two common neighbours there is a 4-cycle.  Otherwise merge y into x: the quotient has one
vertex fewer, still has minimum degree at least three, and each of its cycles avoids the
merged vertex, or uses two edges coming from x, or two edges coming from y, so it lifts to
a cycle of G of the same length; the remaining possibility, one edge from each, is a simple
x-y path of that length.  Path linkage at an edge excludes a proper 2-colouring, and pairs
with a common neighbour are joined by a 2-path, so the graph is connected.

The identification argument was written, without Lean, in a team note on this problem dated
2026-11-29; the cubic / mixed split with its edge and vertex deletions is that of R1.
-/

namespace OMA.R_Erdos64_erdos_64_R6

open SimpleGraph

-- The cubic case.
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → G.Connected → ¬ G.IsBipartite →
    (∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

-- The noncubic case after removing dispensable edges and vertices.
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    G.Connected → ¬ G.IsBipartite →
    (∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) →
    (∀ x y : V, x ≠ y → (∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem nonempty_of_min_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : 3 ≤ G.minDegree) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hv | hv
  · have := hv
    have hz := G.minDegree_of_subsingleton
    omega
  · exact hv

theorem delete_edge_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (minimum : 3 ≤ G.minDegree)
    (ha : 3 < G.degree a) (hb : 3 < G.degree b) (x : V) :
    3 ≤ (G.deleteEdges {s(a, b)}).degree x := by
  let H := G.deleteEdges {s(a, b)}
  change 3 ≤ H.degree x
  let removed : Finset V := if x = a then {b} else if x = b then {a} else ∅
  have inclusion : G.neighborFinset x ⊆ H.neighborFinset x ∪ removed := by
    intro y hy
    have adj := (G.mem_neighborFinset x y).mp hy
    apply Finset.mem_union.mpr
    by_cases h : s(x, y) = s(a, b)
    · right
      rcases (Sym2.mk_eq_mk_iff (p := (x, y)) (q := (a, b))).mp h with hd | hd
      · have hx : x = a := congrArg Prod.fst hd
        have hyb : y = b := congrArg Prod.snd hd
        simp [removed, hx, hyb]
      · have hx : x = b := congrArg Prod.fst hd
        have hya : y = a := congrArg Prod.snd hd
        by_cases hab : a = b <;> simp [removed, hx, hya, hab, eq_comm]
    · left
      apply (H.mem_neighborFinset x y).mpr
      exact SimpleGraph.deleteEdges_adj.mpr ⟨adj, by simpa using h⟩
  have cardinal : G.degree x ≤ H.degree x + removed.card := by
    simpa only [card_neighborFinset_eq_degree] using
      (Finset.card_le_card inclusion).trans (Finset.card_union_le _ _)
  have loss : removed.card ≤ 1 := by
    dsimp [removed]
    split
    · simp
    · split <;> simp
  by_cases endpoints : x = a ∨ x = b
  · have larger : 3 < G.degree x := endpoints.elim (fun hx => hx.symm ▸ ha)
      (fun hx => hx.symm ▸ hb)
    omega
  · have noLoss : removed.card = 0 := by simp [removed, (not_or.mp endpoints).1,
      (not_or.mp endpoints).2]
    have lower := minimum.trans (G.minDegree_le_degree x)
    omega

/-- A walk of the quotient that avoids the merged vertex is a walk of the original graph. -/
theorem lift_walk {V : Type} (G : SimpleGraph V) (x y : V) (G' : SimpleGraph {v // v ≠ y})
    (hG' : ∀ u w : {v // v ≠ y}, G'.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1))
    {a b : {v // v ≠ y}} (q : G'.Walk a b) (hx : ∀ v ∈ q.support, v.1 ≠ x) :
    ∃ q2 : G.Walk a.1 b.1, q2.support = q.support.map Subtype.val ∧
      q2.edges = q.edges.map (Sym2.map Subtype.val) := by
  induction q with
  | nil => exact ⟨Walk.nil, by simp, by simp⟩
  | @cons a m b h q ih =>
    obtain ⟨q2, hs, he⟩ := ih (fun v hv => hx v (by simp [hv]))
    have hadj : G.Adj a.1 m.1 := by
      rcases hG' _ _ h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 (hx _ (by simp))
      · exact absurd h1 (hx _ (by simp))
    exact ⟨Walk.cons hadj q2, by simp [hs], by simp [he]⟩

/-- Closing a path through an outside vertex adjacent to both ends gives a cycle. -/
theorem close_cycle {V : Type} (G : SimpleGraph V) {z a b : V} (q : G.Walk a b)
    (hq : q.IsPath) (hz : z ∉ q.support) (h1 : G.Adj z a) (h2 : G.Adj b z) (hab : a ≠ b) :
    (Walk.cons h1 (q.concat h2)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hq.concat hz h2, ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append]
  intro hmem
  rcases List.mem_append.mp hmem with h | h
  · exact hz (q.fst_mem_support_of_mem_edges h)
  · rw [List.mem_singleton] at h
    rcases Sym2.eq_iff.mp h with ⟨hzb, _⟩ | ⟨_, hab'⟩
    · exact hz (hzb ▸ q.end_mem_support)
    · exact hab hab'

/-- A cycle of the quotient through the merged vertex lifts to a cycle of the same length,
or splits into a simple path between the two merged vertices of that length. -/
theorem lift_cycle_at {V : Type} (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (G' : SimpleGraph {v // v ≠ y})
    (hG' : ∀ u w : {v // v ≠ y}, G'.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1))
    {x' : {v // v ≠ y}} (hx' : x'.1 = x) (C : G'.Walk x' x') (hC : C.IsCycle) :
    (∃ (v2 : V) (C2 : G.Walk v2 v2), C2.IsCycle ∧ C2.length = C.length) ∨
    (∃ p : G.Walk x y, p.IsPath ∧ p.length = C.length) := by
  cases C with
  | nil => exact absurd hC (by simp)
  | @cons _ u _ h p =>
    rw [Walk.cons_isCycle_iff] at hC
    obtain ⟨hp, hedge⟩ := hC
    have hr : p.reverse.IsPath := hp.reverse
    have hredges : p.reverse.edges = p.edges.reverse := p.edges_reverse
    have hrlen : p.reverse.length = p.length := p.length_reverse
    generalize p.reverse = r at hr hredges hrlen
    cases r with
    | nil => exact absurd h (G'.irrefl)
    | @cons _ w _ h' q =>
      rw [Walk.cons_isPath_iff] at hr
      obtain ⟨hqpath, hxq⟩ := hr
      have hwu' : w ≠ u := by
        intro e
        subst e
        apply hedge
        have : s(x', w) ∈ (Walk.cons h' q).edges := by simp
        rw [hredges] at this
        exact List.mem_reverse.mp this
      have hq_avoid : ∀ v ∈ q.support, v.1 ≠ x := by
        intro v hv hvx
        have : v = x' := Subtype.ext (hvx.trans hx'.symm)
        exact hxq (this ▸ hv)
      obtain ⟨q2, hs, he⟩ := lift_walk G x y G' hG' q hq_avoid
      have hq2path : q2.IsPath := by
        rw [Walk.isPath_def, hs]
        exact List.Nodup.map Subtype.val_injective (q.isPath_def.mp hqpath)
      have hq2len : q2.length = q.length := by
        have h1 := q2.length_support
        have h2 := q.length_support
        rw [hs, List.length_map] at h1
        omega
      have hxq2 : x ∉ q2.support := by
        rw [hs]
        intro hmem
        obtain ⟨v, hv, hvx⟩ := List.mem_map.mp hmem
        exact hq_avoid v hv hvx
      have hyq2 : y ∉ q2.support := by
        rw [hs]
        intro hmem
        obtain ⟨v, _, hvy⟩ := List.mem_map.mp hmem
        exact v.2 hvy
      have hwu : w.1 ≠ u.1 := fun e => hwu' (Subtype.ext e)
      have hu : G.Adj x u.1 ∨ G.Adj y u.1 := by
        rcases hG' _ _ h with h1 | ⟨_, h1⟩ | ⟨h1, _⟩
        · left
          rw [← hx']
          exact h1
        · right
          exact h1
        · exact absurd h1 (hq_avoid u q.end_mem_support)
      have hw : G.Adj x w.1 ∨ G.Adj y w.1 := by
        rcases hG' _ _ h' with h1 | ⟨_, h1⟩ | ⟨h1, _⟩
        · left
          rw [← hx']
          exact h1
        · right
          exact h1
        · exact absurd h1 (hq_avoid w q.start_mem_support)
      have hlen : (Walk.cons h p).length = q2.length + 2 := by
        simp only [Walk.length_cons] at hrlen ⊢
        omega
      rcases hw with hw | hw <;> rcases hu with hu | hu
      · left
        refine ⟨x, Walk.cons hw (q2.concat hu.symm),
          close_cycle G q2 hq2path hxq2 hw hu.symm hwu, ?_⟩
        rw [hlen]
        simp [Walk.length_concat]
      · right
        refine ⟨Walk.cons hw (q2.concat hu.symm), ?_, ?_⟩
        · rw [Walk.cons_isPath_iff]
          refine ⟨hq2path.concat hyq2 hu.symm, ?_⟩
          rw [Walk.support_concat]
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h1
          · exact hxq2 h1
          · exact hxy (List.mem_singleton.mp h1)
        · rw [hlen]
          simp [Walk.length_concat]
      · right
        refine ⟨(Walk.cons hw (q2.concat hu.symm)).reverse, ?_, ?_⟩
        · apply Walk.IsPath.reverse
          rw [Walk.cons_isPath_iff]
          refine ⟨hq2path.concat hxq2 hu.symm, ?_⟩
          rw [Walk.support_concat]
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h1
          · exact hyq2 h1
          · exact hxy (List.mem_singleton.mp h1).symm
        · rw [hlen]
          simp
      · left
        refine ⟨y, Walk.cons hw (q2.concat hu.symm),
          close_cycle G q2 hq2path hyq2 hw hu.symm hwu, ?_⟩
        rw [hlen]
        simp [Walk.length_concat]

/-- Every cycle of the quotient lifts to a cycle of the same length, or splits into a simple
path between the two merged vertices of that length. -/
theorem lift_cycle {V : Type} (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (G' : SimpleGraph {v // v ≠ y})
    (hG' : ∀ u w : {v // v ≠ y}, G'.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1))
    {v : {v // v ≠ y}} (C : G'.Walk v v) (hC : C.IsCycle) :
    (∃ (v2 : V) (C2 : G.Walk v2 v2), C2.IsCycle ∧ C2.length = C.length) ∨
    (∃ p : G.Walk x y, p.IsPath ∧ p.length = C.length) := by
  classical
  by_cases hx : ∀ u ∈ C.support, u.1 ≠ x
  · left
    obtain ⟨C2, hs, he⟩ := lift_walk G x y G' hG' C hx
    have hlen : C2.length = C.length := by
      have h1 := C2.length_support
      have h2 := C.length_support
      rw [hs, List.length_map] at h1
      omega
    have h3 := hC.three_le_length
    refine ⟨v.1, C2, ?_, hlen⟩
    rw [Walk.isCycle_def] at hC ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def, he]
      exact List.Nodup.map (Sym2.map.injective Subtype.val_injective)
        ((Walk.isTrail_def _).mp hC.1)
    · intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    · rw [hs, ← List.map_tail]
      exact List.Nodup.map Subtype.val_injective hC.2.2
  · push Not at hx
    obtain ⟨x', hx'mem, hx'val⟩ := hx
    have key := lift_cycle_at G x y hxy G' hG' hx'val (C.rotate x' hx'mem) (hC.rotate hx'mem)
    simpa using key

/-- Merging two vertices whose only possible common neighbour has degree at least four keeps
the minimum degree at least three. -/
theorem merged_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y)
    (hno : ∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w)
    (hunique : ∀ w1 w2, G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (G' : SimpleGraph {v // v ≠ y}) [Fintype {v // v ≠ y}] [DecidableRel G'.Adj]
    (hG' : ∀ u w : {v // v ≠ y}, u ≠ w →
      (G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1)) → G'.Adj u w)
    (u : {v // v ≠ y}) : 3 ≤ G'.degree u := by
  let g : V → {v // v ≠ y} := fun w => if h : w = y then ⟨x, hxy⟩ else ⟨w, h⟩
  have gy : g y = ⟨x, hxy⟩ := by simp [g]
  have gne : ∀ w (h : w ≠ y), g w = ⟨w, h⟩ := by
    intro w h
    simp [g, h]
  by_cases hux : u.1 = x
  · let T : Finset V := (G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}
    have hinter : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at ha hb
      exact hunique a b ha.1 ha.2 hb.1 hb.2
    have h5 : 5 ≤ (G.neighborFinset x ∪ G.neighborFinset y).card := by
      have hsum := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hsum
      have := hdeg x
      have := hdeg y
      omega
    have h3 : 3 ≤ T.card := by
      have h1 := Finset.le_card_sdiff ({x, y} : Finset V)
        (G.neighborFinset x ∪ G.neighborFinset y)
      have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
      change 3 ≤ ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card
      omega
    have hT : ∀ w ∈ T, (G.Adj x w ∨ G.Adj y w) ∧ w ≠ x ∧ w ≠ y := by
      intro w hw
      simpa [T] using hw
    have hle : T.card ≤ (G'.neighborFinset u).card := by
      apply Finset.card_le_card_of_injOn g
      · intro w hw
        obtain ⟨hadj, hwx, hwy⟩ := hT w hw
        rw [Finset.mem_coe, mem_neighborFinset, gne w hwy]
        apply hG'
        · intro e
          exact hwx (by rw [← hux, e])
        · rcases hadj with h | h
          · left
            rw [hux]
            exact h
          · right
            left
            exact ⟨hux, h⟩
      · intro w1 hw1 w2 hw2 e
        have a1 := (hT w1 hw1).2.2
        have a2 := (hT w2 hw2).2.2
        rw [gne w1 a1, gne w2 a2] at e
        exact congrArg Subtype.val e
    rw [← card_neighborFinset_eq_degree]
    omega
  · have hmaps : ∀ w, G.Adj u.1 w → G'.Adj u (g w) := by
      intro w hadj
      by_cases hwy : w = y
      · rw [hwy, gy]
        apply hG'
        · intro e
          exact hux (congrArg Subtype.val e)
        · right
          right
          exact ⟨rfl, hwy ▸ hadj.symm⟩
      · rw [gne w hwy]
        apply hG'
        · intro e
          exact hadj.ne (congrArg Subtype.val e)
        · left
          exact hadj
    by_cases hboth : G.Adj x u.1 ∧ G.Adj y u.1
    · have hbig := hno u.1 hboth.1 hboth.2
      have hle : ((G.neighborFinset u.1).erase y).card ≤ (G'.neighborFinset u).card := by
        apply Finset.card_le_card_of_injOn g
        · intro w hw
          rw [Finset.mem_coe, Finset.mem_erase, mem_neighborFinset] at hw
          rw [Finset.mem_coe, mem_neighborFinset]
          exact hmaps w hw.2
        · intro w1 hw1 w2 hw2 e
          rw [Finset.mem_coe, Finset.mem_erase] at hw1 hw2
          rw [gne w1 hw1.1, gne w2 hw2.1] at e
          exact congrArg Subtype.val e
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u.1 y).mpr hboth.2.symm),
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
      omega
    · have hle : (G.neighborFinset u.1).card ≤ (G'.neighborFinset u).card := by
        apply Finset.card_le_card_of_injOn g
        · intro w hw
          rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
          exact hmaps w hw
        · intro w1 hw1 w2 hw2 e
          have a1 : G.Adj u.1 w1 := (G.mem_neighborFinset u.1 w1).mp hw1
          have a2 : G.Adj u.1 w2 := (G.mem_neighborFinset u.1 w2).mp hw2
          by_cases h1 : w1 = y <;> by_cases h2 : w2 = y
          · rw [h1, h2]
          · exfalso
            rw [h1, gy, gne w2 h2] at e
            have hw2x : x = w2 := congrArg Subtype.val e
            exact hboth ⟨hw2x ▸ a2.symm, h1 ▸ a1.symm⟩
          · exfalso
            rw [h2, gy, gne w1 h1] at e
            have hw1x : w1 = x := congrArg Subtype.val e
            exact hboth ⟨hw1x ▸ a1.symm, h2 ▸ a2.symm⟩
          · rw [gne w1 h1, gne w2 h2] at e
            exact congrArg Subtype.val e
      have := hdeg u.1
      rw [← card_neighborFinset_eq_degree] at this ⊢
      omega

/-- The identification step: for a pair whose only possible common neighbour has degree at
least four, either the two vertices are joined by a simple path of length a power of two, or
the graph has a cycle of such a length (given the statement for all graphs on fewer
vertices). -/
theorem merge_step {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : 3 ≤ G.minDegree) (x y : V) (hxy : x ≠ y)
    (hno : ∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w)
    (hunique : ∀ w1 w2, G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2)
    (ih : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∨
    (∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) := by
  classical
  have hdeg : ∀ v, 3 ≤ G.degree v := fun v => minimum.trans (G.minDegree_le_degree v)
  let G' : SimpleGraph {v // v ≠ y} := SimpleGraph.fromRel
    (fun u w => G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1))
  have hG'1 : ∀ u w : {v // v ≠ y}, G'.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1) := by
    intro u w h
    rcases h.2 with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  have hG'2 : ∀ u w : {v // v ≠ y}, u ≠ w →
      (G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1)) → G'.Adj u w := by
    intro u w hne h
    refine ⟨hne, ?_⟩
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  have : Nonempty {v // v ≠ y} := ⟨⟨x, hxy⟩⟩
  have minimum' : 3 ≤ G'.minDegree :=
    G'.le_minDegree_of_forall_le_degree 3
      (merged_degree G x y hxy hno hunique hdeg G' hG'2)
  have smaller : Fintype.card {v // v ≠ y} < Fintype.card V :=
    Fintype.card_subtype_lt (x := y) (fun h => h rfl)
  obtain ⟨k, v, C, hk, hC, hl⟩ := ih _ G' smaller minimum'
  rcases lift_cycle G x y hxy G' hG'1 C hC with ⟨v2, C2, hC2, hl2⟩ | ⟨p, hp, hl2⟩
  · exact Or.inl ⟨k, v2, C2, hk, hC2, hl2.trans hl⟩
  · exact Or.inr ⟨k, p, hk, hp, hl2.trans hl⟩

/-- Two distinct vertices with two common neighbours lie on a cycle of length four. -/
theorem four_cycle {V : Type} (G : SimpleGraph V) {x y w1 w2 : V} (hxy : x ≠ y)
    (hw : w1 ≠ w2) (h1 : G.Adj x w1) (h2 : G.Adj y w1) (h3 : G.Adj x w2) (h4 : G.Adj y w2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  have hq : (Walk.cons h2.symm Walk.nil : G.Walk w1 y).IsPath := by
    simp [Walk.cons_isPath_iff, h2.ne.symm]
  have hz : x ∉ (Walk.cons h2.symm Walk.nil : G.Walk w1 y).support := by
    simp [h1.ne, hxy]
  have hc := close_cycle G ((Walk.cons h2.symm Walk.nil : G.Walk w1 y).concat h4) ?_ ?_ h1
    h3.symm hw
  · exact ⟨2, x, _, le_refl 2, hc, by simp [Walk.length_concat]⟩
  · exact hq.concat (by simp [hw.symm, h4.ne.symm]) h4
  · rw [Walk.support_concat]
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hz h
    · exact h3.ne (List.mem_singleton.mp h)

/-- Path linkage rules out a proper two-colouring. -/
theorem not_bipartite_of_linked {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : 3 ≤ G.minDegree)
    (linked : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) :
    ¬ G.IsBipartite := by
  rintro ⟨c0⟩
  let c : G.Coloring Bool := recolorOfEquiv G finTwoEquiv c0
  obtain ⟨x⟩ := nonempty_of_min_degree G minimum
  have positive : 0 < G.degree x := Nat.lt_of_lt_of_le (by decide)
    (minimum.trans (G.minDegree_le_degree x))
  obtain ⟨y, hadj⟩ := (G.degree_pos_iff_exists_adj x).mp positive
  have hno : ∀ w, G.Adj x w → ¬ G.Adj y w := by
    intro w h1 h2
    have a0 := c.valid hadj
    have a1 := c.valid h1
    have a2 := c.valid h2
    revert a0 a1 a2
    cases c x <;> cases c y <;> cases c w <;> simp
  obtain ⟨k, p, hk, _, hl⟩ := linked x y hadj.ne hno
  have heven : Even p.length := by
    rw [hl]
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hiff := (c.even_length_iff_congr p).mp heven
  exact c.valid hadj (Bool.eq_iff_iff.mpr hiff)

/-- Path linkage makes the graph connected. -/
theorem connected_of_linked {V : Type} [Nonempty V] (G : SimpleGraph V)
    (linked : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) :
    G.Connected := by
  refine ⟨fun x y => ?_⟩
  by_cases hxy : x = y
  · rw [hxy]
  by_cases hcommon : ∀ w, G.Adj x w → ¬ G.Adj y w
  · obtain ⟨_, p, _⟩ := linked x y hxy hcommon
    exact ⟨p⟩
  · push Not at hcommon
    obtain ⟨w, h1, h2⟩ := hcommon
    exact ⟨Walk.cons h1 (Walk.cons h2.symm Walk.nil)⟩

theorem solve_restricted (cubic : H1) (mixed : H2) (n : ℕ) :
    ∀ (m : ℕ) (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V = n → G.edgeFinset.card = m → 3 ≤ G.minDegree →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ihV =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihE =>
      intro V G finite dec hn hm minimum
      classical
      have : Nonempty V := nonempty_of_min_degree G minimum
      by_cases square : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 →
          G.Adj y w2 → w1 = w2
      swap
      · push Not at square
        obtain ⟨x, y, w1, w2, hxy, h1, h2, h3, h4, hw⟩ := square
        exact four_cycle G hxy hw h1 h2 h3 h4
      by_cases linked : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → G.Adj y w → 3 < G.degree w) →
          ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k
      swap
      · push Not at linked
        obtain ⟨x, y, hxy, hno, hnopath⟩ := linked
        rcases merge_step G minimum x y hxy hno (fun w1 w2 => square x y w1 w2 hxy)
          (fun W H _ _ hlt hmin => ihV _ (hn ▸ hlt) _ W H rfl rfl hmin) with
          h | ⟨k, p, hk, hp, hl⟩
        · exact h
        · exact absurd hl (hnopath k p hk hp)
      have linked0 : ∀ x y : V, x ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
          ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k :=
        fun x y hxy hno => linked x y hxy (fun w h1 h2 => absurd h2 (hno w h1))
      have connected : G.Connected := connected_of_linked G linked0
      have odd : ¬ G.IsBipartite := not_bipartite_of_linked G minimum linked0
      by_cases uniform : ∀ v, G.degree v = 3
      · exact cubic V G uniform connected odd square linked0
      have mixedDegrees : ∃ v, 3 < G.degree v := by
        rw [not_forall] at uniform
        obtain ⟨v, hv⟩ := uniform
        have lower := minimum.trans (G.minDegree_le_degree v)
        exact ⟨v, by omega⟩
      by_cases edgeCondition : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3
      · by_cases vertexCondition : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3
        · exact mixed V G minimum mixedDegrees edgeCondition vertexCondition connected odd
            square linked
        · rw [not_forall] at vertexCondition
          obtain ⟨a, bad⟩ := vertexCondition
          let S : Set V := {v | v ≠ a}
          let H := G.induce S
          have positive : 0 < G.degree a := Nat.lt_of_lt_of_le (by decide)
            (minimum.trans (G.minDegree_le_degree a))
          obtain ⟨neighbor, hneighbor⟩ := (G.degree_pos_iff_exists_adj a).mp positive
          have : Nonempty S := ⟨⟨neighbor, hneighbor.ne.symm⟩⟩
          have minimumH : 3 ≤ H.minDegree := by
            apply H.le_minDegree_of_forall_le_degree
            intro x
            have lower := minimum.trans (G.minDegree_le_degree x.val)
            by_cases hx : G.Adj x.val a
            · have higher : 3 < G.degree x.val := by
                have ne : G.degree x.val ≠ 3 := fun eq => bad ⟨x.val, hx.symm, eq⟩
                omega
              have erased : (H.neighborFinset x).map (.subtype (· ∈ S)) =
                  (G.neighborFinset x.val).erase a := by
                rw [SimpleGraph.map_neighborFinset_induce]
                ext y
                simp [S, and_comm]
              have cards := congrArg Finset.card erased
              rw [Finset.card_map, card_neighborFinset_eq_degree,
                Finset.card_erase_of_mem ((G.mem_neighborFinset x.val a).mpr hx),
                card_neighborFinset_eq_degree] at cards
              omega
            · have unchanged : H.degree x = G.degree x.val :=
                SimpleGraph.degree_induce_of_neighborSet_subset
                  (fun y hy eq => hx (eq ▸ hy))
              omega
          have hv : Fintype.card S < Fintype.card V :=
            Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
              (b := a) (fun ⟨x, eq⟩ => x.property eq)
          obtain ⟨k, v, c, hk, hc, hl⟩ := ihV _ (hn ▸ hv) _ S H rfl rfl minimumH
          let lift : H →g G := ⟨Subtype.val, fun h => h⟩
          exact ⟨k, v.val, c.map lift, hk, hc.map Subtype.val_injective, by simpa using hl⟩
      · push Not at edgeCondition
        obtain ⟨a, b, hadj, ha, hb⟩ := edgeCondition
        have hda := minimum.trans (G.minDegree_le_degree a)
        have hdb := minimum.trans (G.minDegree_le_degree b)
        let H := G.deleteEdges {s(a, b)}
        have minimumH : 3 ≤ H.minDegree :=
          H.le_minDegree_of_forall_le_degree 3
            (delete_edge_degree G a b minimum (by omega) (by omega))
        have reduced : H.edgeFinset = G.edgeFinset.erase s(a, b) := by
          ext e
          simp [H, edgeSet_deleteEdges, and_comm]
        have edgeOf : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        have strict : H.edgeFinset.card < G.edgeFinset.card := by
          rw [reduced]
          exact Finset.card_erase_lt_of_mem edgeOf
        obtain ⟨k, v, c, hk, hc, hl⟩ := ihE _ (hm ▸ strict) V H hn rfl minimumH
        let leG : H ≤ G := G.deleteEdges_le _
        exact ⟨k, v, c.mapLe leG, hk, hc.mapLe leG, by simpa using hl⟩

theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro cubic mixed V G finite dec minimum
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let i : H ≃g G := SimpleGraph.Iso.comap e G
  have minimumH : 3 ≤ H.minDegree := i.minDegree_eq ▸ minimum
  obtain ⟨k, v, c, hk, hc, hl⟩ := solve_restricted cubic mixed _ _ _ H rfl rfl minimumH
  exact ⟨k, i v, c.map i.toHom, hk, hc.map i.injective, by simpa using hl⟩

end OMA.R_Erdos64_erdos_64_R6
