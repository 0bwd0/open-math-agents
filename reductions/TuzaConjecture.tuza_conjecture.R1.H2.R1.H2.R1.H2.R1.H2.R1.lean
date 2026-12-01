import OMAReductions.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Reduction of step TuzaConjecture.tuza_conjecture.R1.H2.R1.H2.R1.H2.R1.H2 (Tuza's bound for the
graphs with `ν = 4`, no drop, and a triangle `a b c` with distinct further apexes `x` on `ab`,
`y` on `ac`, `z` on `bc`).

Call `a b x`, `a c y`, `b c z` the petals; they are pairwise edge-disjoint. Call `ax`, `bx`, `ay`,
`cy`, `bz`, `cz` the outer edges.

* `drop_of_cover`: if `S` is a set of pairwise edge-disjoint triangles and every triangle sharing
  an edge with a member of `S` contains an edge of `F`, then deleting `F` lowers `ν` by at least
  the size of `S`. With `|F| ≤ 2 |S|` and `|S| < ν` that is a drop.
* `crossing`: split the six vertices `a b c x y z` into two triples `P`, `Q`. The six pairs inside
  `P` and inside `Q` meet every triangle inside the six vertices, and every petal edge inside `P`
  or inside `Q` with any third vertex. So unless some petal edge with one end in `P` and the other
  in `Q` has a common neighbour of its ends outside the six vertices, these six pairs and the
  three petals are a drop with `k = 3`.

With `P = a b c` the petal edges between `P` and `Q` are the outer edges. In a graph with no drop
some outer edge therefore has a common neighbour `w` of its ends outside the six vertices. After
relabelling, the edge is `ax`, and the step follows from

* `H1`: the bound when `w` is also adjacent to `b`, the third vertex of the petal `a b x`;
* `H2`: the bound when `w` is not adjacent to `b`.

Credit: @UrielSC26
-/

namespace OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1

open TuzaConjecture

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G = 4 →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (∃ a b c x y z w : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧
      G.Adj a y ∧ G.Adj c y ∧ G.Adj b z ∧ G.Adj c z ∧
      x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      w ≠ b ∧ w ≠ c ∧ w ≠ y ∧ w ≠ z ∧ G.Adj w a ∧ G.Adj w x ∧ G.Adj w b) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), trianglePackingNumber G = 4 →
    (∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G → F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k) →
    (∃ a b c x y z w : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧ G.Adj a x ∧ G.Adj b x ∧
      G.Adj a y ∧ G.Adj c y ∧ G.Adj b z ∧ G.Adj c z ∧
      x ≠ c ∧ y ≠ b ∧ z ≠ a ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      w ≠ b ∧ w ≠ c ∧ w ≠ y ∧ w ≠ z ∧ G.Adj w a ∧ G.Adj w x ∧ ¬ G.Adj w b) →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

section finset

variable {V : Type} [DecidableEq V]

lemma two_of {t : Finset V} {p q r : V} (h : 2 ≤ (t ∩ {p, q, r}).card) :
    (p ∈ t ∧ q ∈ t) ∨ (p ∈ t ∧ r ∈ t) ∨ (q ∈ t ∧ r ∈ t) := by
  by_contra hc
  simp only [not_or, not_and] at hc
  obtain ⟨c1, c2, c3⟩ := hc
  have : (t ∩ {p, q, r}).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu w hw => ?_
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with ⟨hut, rfl | rfl | rfl⟩ <;> rcases hw with ⟨hwt, rfl | rfl | rfl⟩ <;>
      first
      | rfl
      | exact absurd hwt (c1 hut)
      | exact absurd hut (c1 hwt)
      | exact absurd hwt (c2 hut)
      | exact absurd hut (c2 hwt)
      | exact absurd hwt (c3 hut)
      | exact absurd hut (c3 hwt)
  omega

lemma third {t : Finset V} (ht : t.card = 3) {p q : V} (pq : p ≠ q) :
    ∃ x ∈ t, x ≠ p ∧ x ≠ q := by
  by_contra hno
  have hsub : t ⊆ {p, q} := fun y hy => by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hy'
    simp only [not_or] at hy'
    exact hno ⟨y, hy, hy'.1, hy'.2⟩
  have := Finset.card_le_card hsub
  rw [ht, Finset.card_pair pq] at this
  omega

end finset

section packing

variable {V : Type} [Fintype V]

lemma bdd (G : SimpleGraph V) :
    BddAbove {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n} :=
  ⟨Nat.card (Finset V), fun _ ⟨T, _, hT⟩ => hT ▸ Set.ncard_le_card T⟩

lemma packing_le (G : SimpleGraph V) {T : Set (Finset V)} (h : IsTrianglePacking G T) :
    T.ncard ≤ trianglePackingNumber G :=
  le_csSup (bdd G) ⟨T, h, rfl⟩

lemma exists_packing (G : SimpleGraph V) :
    ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = trianglePackingNumber G := by
  have hne : {n | ∃ T : Set (Finset V), IsTrianglePacking G T ∧ T.ncard = n}.Nonempty :=
    ⟨0, ∅, ⟨fun t ht => absurd ht (Set.notMem_empty t),
      fun t ht => absurd ht (Set.notMem_empty t)⟩, Set.ncard_empty _⟩
  exact Nat.sSup_mem hne (bdd G)

/-- If every triangle sharing an edge with a member of the packing `S` contains an edge of `F`,
deleting `F` lowers `ν` by at least the size of `S`: a maximum packing of the rest has no triangle
sharing an edge with a member of `S`, so it stays a packing after adding `S`. -/
lemma drop_of_cover (G : SimpleGraph V) {S : Set (Finset V)} (hS : IsTrianglePacking G S)
    (F : Finset (Sym2 V))
    (hcov : ∀ t : Finset V, G.IsNClique 3 t → ∀ T ∈ S, 2 ≤ ((t : Set V) ∩ (T : Set V)).ncard →
      ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ s(u, v) ∈ F) :
    trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + S.ncard ≤
      trianglePackingNumber G := by
  have hle : G.deleteEdges (F : Set (Sym2 V)) ≤ G := SimpleGraph.deleteEdges_le _
  obtain ⟨P, hP, hPc⟩ := exists_packing (G.deleteEdges (F : Set (Sym2 V)))
  have key : ∀ T' ∈ P, ∀ T ∈ S, ((T' : Set V) ∩ (T : Set V)).ncard ≤ 1 := by
    intro T' hT' T hT
    by_contra hlt
    obtain ⟨u, hu, v, hv, huv, huvF⟩ := hcov T' ((hP.1 T' hT').mono hle) T hT (by omega)
    have hadj := (hP.1 T' hT').1 (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 (Finset.mem_coe.2 huvF)
  have hdisj : Disjoint P S := by
    rw [Set.disjoint_left]
    intro T hTP hTS
    have h := key T hTP T hTS
    rw [Set.inter_self, Set.ncard_coe_finset, (hS.1 T hTS).card_eq] at h
    omega
  have hpack : IsTrianglePacking G (P ∪ S) := by
    refine ⟨?_, ?_⟩
    · rintro u (hu | hu)
      · exact (hP.1 u hu).mono hle
      · exact hS.1 u hu
    · rintro u1 (h1 | h1) u2 (h2 | h2) hne
      · exact hP.2 u1 h1 u2 h2 hne
      · exact key u1 h1 u2 h2
      · rw [Set.inter_comm]
        exact key u2 h2 u1 h1
      · exact hS.2 u1 h1 u2 h2 hne
  have hcount := packing_le G hpack
  rw [Set.ncard_union_eq hdisj (Set.toFinite P) (Set.toFinite S)] at hcount
  omega

/-- The three petals of a triangle `a b c` with distinct further apexes `x`, `y`, `z` are three
pairwise edge-disjoint triangles. -/
lemma petals_packing [DecidableEq V] (G : SimpleGraph V) {a b c x y z : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hcy : G.Adj c y) (hbz : G.Adj b z) (hcz : G.Adj c z)
    (n1 : x ≠ c) (n2 : y ≠ b) (n3 : z ≠ a) (n4 : x ≠ y) (n5 : x ≠ z) (n6 : y ≠ z) :
    IsTrianglePacking G ({{a, b, x}, {a, c, y}, {b, c, z}} : Set (Finset V)) ∧
      ({{a, b, x}, {a, c, y}, {b, c, z}} : Set (Finset V)).ncard = 3 := by
  have nab := hab.ne
  have nac := hac.ne
  have nbc := hbc.ne
  have nax := hax.ne
  have nbx := hbx.ne
  have nay := hay.ne
  have ncy := hcy.ne
  have nbz := hbz.ne
  have ncz := hcz.ne
  have T1 : G.IsNClique 3 {a, b, x} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hax, hbx⟩
  have T2 : G.IsNClique 3 {a, c, y} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hac, hay, hcy⟩
  have T3 : G.IsNClique 3 {b, c, z} := SimpleGraph.is3Clique_triple_iff.mpr ⟨hbc, hbz, hcz⟩
  have i12 : (({a, b, x} : Finset V) ∩ {a, c, y}).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {a}) ?_) (by simp)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    grind
  have i13 : (({a, b, x} : Finset V) ∩ {b, c, z}).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {b}) ?_) (by simp)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    grind
  have i23 : (({a, c, y} : Finset V) ∩ {b, c, z}).card ≤ 1 := by
    refine le_trans (Finset.card_le_card (t := {c}) ?_) (by simp)
    intro v hv
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    grind
  have d12 : ({a, b, x} : Finset V) ≠ {a, c, y} := by
    intro h
    rw [h, Finset.inter_self, T2.card_eq] at i12
    omega
  have d13 : ({a, b, x} : Finset V) ≠ {b, c, z} := by
    intro h
    rw [h, Finset.inter_self, T3.card_eq] at i13
    omega
  have d23 : ({a, c, y} : Finset V) ≠ {b, c, z} := by
    intro h
    rw [h, Finset.inter_self, T3.card_eq] at i23
    omega
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro u (rfl | rfl | rfl)
    · exact T1
    · exact T2
    · exact T3
  · rintro u1 (rfl | rfl | rfl) u2 (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · rw [← Finset.coe_inter, Set.ncard_coe_finset]
      exact i12
    · rw [← Finset.coe_inter, Set.ncard_coe_finset]
      exact i13
    · rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_comm]
      exact i12
    · exact absurd rfl hne
    · rw [← Finset.coe_inter, Set.ncard_coe_finset]
      exact i23
    · rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_comm]
      exact i13
    · rw [← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_comm]
      exact i23
    · exact absurd rfl hne
  · have m1 : ({a, b, x} : Finset V) ∉ ({{a, c, y}, {b, c, z}} : Set (Finset V)) := by
      rintro (h | h)
      · exact d12 h
      · exact d13 h
    rw [Set.ncard_insert_of_notMem m1 (Set.toFinite _), Set.ncard_pair d23]

end packing

/-- The two hypotheses give the bound once an outer edge `ax` has a common neighbour `w` of its
ends outside the six vertices: `w` is adjacent to `b` or it is not. -/
lemma split (h1 : H1) (h2 : H2) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hν : trianglePackingNumber G = 4)
    (hrob : ∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G →
      F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k)
    {a b c x y z w : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hcy : G.Adj c y) (hbz : G.Adj b z) (hcz : G.Adj c z)
    (n1 : x ≠ c) (n2 : y ≠ b) (n3 : z ≠ a) (n4 : x ≠ y) (n5 : x ≠ z) (n6 : y ≠ z)
    (wb : w ≠ b) (wc : w ≠ c) (wy : w ≠ y) (wz : w ≠ z) (hwa : G.Adj w a) (hwx : G.Adj w x) :
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G := by
  by_cases hwb : G.Adj w b
  · exact h1 V G hν hrob ⟨a, b, c, x, y, z, w, hab, hac, hbc, hax, hbx, hay, hcy, hbz, hcz,
      n1, n2, n3, n4, n5, n6, wb, wc, wy, wz, hwa, hwx, hwb⟩
  · exact h2 V G hν hrob ⟨a, b, c, x, y, z, w, hab, hac, hbc, hax, hbx, hay, hcy, hbz, hcz,
      n1, n2, n3, n4, n5, n6, wb, wc, wy, wz, hwa, hwx, hwb⟩

lemma iff_of_not_iff {A B C : Prop} (h1 : ¬ (A ↔ B)) (h2 : ¬ (C ↔ A)) : (C ↔ B) := by
  tauto

section sides

variable {V : Type} [DecidableEq V]

/-- Two distinct vertices of `U` on the same side of `P` form one of the pairs inside `P` or inside
the rest of `U`. -/
lemma same_side {U P : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U) (huv : u ≠ v)
    (hiff : u ∈ P ↔ v ∈ P) :
    s(u, v) ∈ P.offDiag.image Sym2.mk.uncurry ∪ (U \ P).offDiag.image Sym2.mk.uncurry := by
  by_cases hup : u ∈ P
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_offDiag.mpr ⟨hup, hiff.mp hup, huv⟩, rfl⟩)
  · have hvp : v ∉ P := fun h => hup (hiff.mpr h)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(u, v), Finset.mem_offDiag.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hu, hup⟩, Finset.mem_sdiff.mpr ⟨hv, hvp⟩, huv⟩, rfl⟩)

/-- With `P` a triple inside a set `U` of at most six vertices there are at most six such pairs. -/
lemma side_card {U P : Finset V} (hPU : P ⊆ U) (hP3 : P.card = 3) (hU6 : U.card ≤ 6) :
    (P.offDiag.image Sym2.mk.uncurry ∪ (U \ P).offDiag.image Sym2.mk.uncurry).card ≤ 6 := by
  have h0 := Finset.card_sdiff_add_card_eq_card hPU
  have h1 := Finset.card_union_le (P.offDiag.image Sym2.mk.uncurry)
    ((U \ P).offDiag.image Sym2.mk.uncurry)
  rw [Sym2.card_image_offDiag, Sym2.card_image_offDiag, hP3] at h1
  have h2 : (U \ P).card.choose 2 ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 (by omega)
  have h3 : Nat.choose 3 2 = 3 := by decide
  omega

/-- Let `E` be a set of pairs of `U` such that no pair of `E` with one end in `P` and the other
outside `P` has a common neighbour of its ends outside `U`. Then a triangle through a pair of `E`
contains two vertices of `U` on the same side of `P`. -/
lemma cross_step (G : SimpleGraph V) {U P : Finset V} {E : Finset (Sym2 V)}
    (hno : ¬ ∃ u v w : V, u ∈ P ∧ v ∉ P ∧ s(u, v) ∈ E ∧ w ∉ U ∧ G.Adj w u ∧ G.Adj w v)
    {t : Finset V} (ht : G.IsNClique 3 t) {p q : V} (hpU : p ∈ U) (hqU : q ∈ U) (hpq : p ≠ q)
    (hpet : s(p, q) ∈ E) (hp : p ∈ t) (hq : q ∈ t) :
    ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧
      s(u, v) ∈ P.offDiag.image Sym2.mk.uncurry ∪ (U \ P).offDiag.image Sym2.mk.uncurry := by
  by_cases hiff : (p ∈ P ↔ q ∈ P)
  · exact ⟨p, hp, q, hq, hpq, same_side hpU hqU hpq hiff⟩
  · obtain ⟨r, hr, hrp, hrq⟩ := third ht.card_eq hpq
    have arp := ht.1 (Finset.mem_coe.2 hr) (Finset.mem_coe.2 hp) hrp
    have arq := ht.1 (Finset.mem_coe.2 hr) (Finset.mem_coe.2 hq) hrq
    have hrU : r ∈ U := by
      by_contra hrU
      by_cases hpP : p ∈ P
      · have hqP : q ∉ P := fun h => hiff ⟨fun _ => h, fun _ => hpP⟩
        exact hno ⟨p, q, r, hpP, hqP, hpet, hrU, arp, arq⟩
      · have hqP : q ∈ P := by
          by_contra hqP
          exact hiff ⟨fun h => absurd h hpP, fun h => absurd h hqP⟩
        have hpet' : s(q, p) ∈ E := by
          rw [show s(q, p) = s(p, q) from Sym2.eq_swap]
          exact hpet
        exact hno ⟨q, p, r, hqP, hpP, hpet', hrU, arq, arp⟩
    by_cases hrp' : (r ∈ P ↔ p ∈ P)
    · exact ⟨r, hr, p, hp, hrp, same_side hrU hpU hrp hrp'⟩
    · exact ⟨r, hr, q, hq, hrq, same_side hrU hqU hrq (iff_of_not_iff hiff hrp')⟩

/-- A petal edge with one end among `a b c` and the other outside is an outer edge. -/
lemma outer_cases {a b c x y z u v : V} (hu : u ∈ ({a, b, c} : Finset V))
    (hv : v ∉ ({a, b, c} : Finset V))
    (hpet : s(u, v) ∈ ({s(a, b), s(a, x), s(b, x), s(a, c), s(a, y), s(c, y), s(b, c), s(b, z),
        s(c, z)} : Finset (Sym2 V))) :
    (u = a ∧ v = x) ∨ (u = b ∧ v = x) ∨ (u = a ∧ v = y) ∨ (u = c ∧ v = y) ∨
      (u = b ∧ v = z) ∨ (u = c ∧ v = z) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu hv
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at hpet
  grind

end sides

/-- In a graph with `ν = 4` and no drop, every split of the six vertices of the configuration into
a triple `P` and the other three is crossed by a petal edge whose ends have a common neighbour
outside the six vertices. Otherwise the pairs inside `P` and inside the other triple meet every
triangle sharing an edge with a petal, and with the three petals they are a drop with `k = 3`. -/
lemma crossing {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hν : trianglePackingNumber G = 4)
    (hrob : ∀ (k : ℕ) (F : Finset (Sym2 V)), 1 ≤ k → k < trianglePackingNumber G →
      F.card ≤ 2 * k →
      trianglePackingNumber G < trianglePackingNumber (G.deleteEdges (F : Set (Sym2 V))) + k)
    {a b c x y z : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hcy : G.Adj c y) (hbz : G.Adj b z) (hcz : G.Adj c z)
    (n1 : x ≠ c) (n2 : y ≠ b) (n3 : z ≠ a) (n4 : x ≠ y) (n5 : x ≠ z) (n6 : y ≠ z)
    {P : Finset V} (hPU : P ⊆ {a, b, c, x, y, z}) (hP3 : P.card = 3) :
    ∃ u v w : V, u ∈ P ∧ v ∉ P ∧
      s(u, v) ∈ ({s(a, b), s(a, x), s(b, x), s(a, c), s(a, y), s(c, y), s(b, c), s(b, z),
        s(c, z)} : Finset (Sym2 V)) ∧
      w ∉ ({a, b, c, x, y, z} : Finset V) ∧ G.Adj w u ∧ G.Adj w v := by
  by_contra hno
  have hF6 := side_card hPU hP3 Finset.card_le_six
  have hcov : ∀ t : Finset V, G.IsNClique 3 t →
      ∀ T ∈ ({{a, b, x}, {a, c, y}, {b, c, z}} : Set (Finset V)),
      2 ≤ ((t : Set V) ∩ (T : Set V)).ncard → ∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧
        s(u, v) ∈ P.offDiag.image Sym2.mk.uncurry ∪
          (({a, b, c, x, y, z} : Finset V) \ P).offDiag.image Sym2.mk.uncurry := by
    intro t ht T hT hsh
    rw [← Finset.coe_inter, Set.ncard_coe_finset] at hsh
    have hT' : T = {a, b, x} ∨ T = {a, c, y} ∨ T = {b, c, z} := by simpa using hT
    rcases hT' with rfl | rfl | rfl
    · rcases two_of hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact cross_step G hno ht (by simp) (by simp) hab.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hax.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hbx.ne (by simp) h1 h2
    · rcases two_of hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact cross_step G hno ht (by simp) (by simp) hac.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hay.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hcy.ne (by simp) h1 h2
    · rcases two_of hsh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact cross_step G hno ht (by simp) (by simp) hbc.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hbz.ne (by simp) h1 h2
      · exact cross_step G hno ht (by simp) (by simp) hcz.ne (by simp) h1 h2
  obtain ⟨hS, hS3⟩ := petals_packing G hab hac hbc hax hbx hay hcy hbz hcz n1 n2 n3 n4 n5 n6
  have hdrop := drop_of_cover G hS _ hcov
  have h3 := hrob 3 _ (by omega) (by omega) (le_trans hF6 (by norm_num))
  rw [hS3] at hdrop
  omega

theorem main : H1 → H2 → OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ G hν hrob hforce
  classical
  obtain ⟨a, b, c, x, y, z, hab, hac, hbc, hax, hbx, hay, hcy, hbz, hcz, n1, n2, n3, n4, n5, n6⟩ :=
    hforce
  -- some outer edge has a common neighbour of its ends outside the six vertices
  have hsub : ({a, b, c} : Finset V) ⊆ {a, b, c, x, y, z} := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨u, v, w, hu, hv, hpet, hw, hwu, hwv⟩ :=
    crossing G hν hrob hab hac hbc hax hbx hay hcy hbz hcz n1 n2 n3 n4 n5 n6 hsub
      (Finset.card_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩)
  have D := outer_cases hu hv hpet
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  obtain ⟨wa, wb, wc, wx, wy, wz⟩ := hw
  -- relabel so that the edge is `ax`
  rcases D with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact split h1 h2 G hν hrob hab hac hbc hax hbx hay hcy hbz hcz n1 n2 n3 n4 n5 n6
      wb wc wy wz hwu hwv
  · exact split h1 h2 G hν hrob hab.symm hbc hac hbx hax hbz hcz hay hcy n1 n3 n2 n5 n4 n6.symm
      wa wc wz wy hwu hwv
  · exact split h1 h2 G hν hrob hac hab hbc.symm hay hcy hax hbx hcz hbz n2 n1 n3 n4.symm n6 n5
      wc wb wx wz hwu hwv
  · exact split h1 h2 G hν hrob hac.symm hbc.symm hab hcy hay hcz hbz hax hbx n2 n3 n1 n6
      n4.symm n5.symm wa wb wz wx hwu hwv
  · exact split h1 h2 G hν hrob hbc hab.symm hac.symm hbz hcz hbx hax hcy hay n3 n1 n2 n5.symm
      n6.symm n4 wc wa wx wy hwu hwv
  · exact split h1 h2 G hν hrob hbc.symm hac.symm hab.symm hcz hbz hcy hay hbx hax n3 n2 n1
      n6.symm n5.symm n4.symm wb wa wy wx hwu hwv

end OMA.R_TuzaConjecture_tuza_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1
