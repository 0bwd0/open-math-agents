import OMAReductions.R_Erdos101_erdos_101_R30

/-! Distinct four-point lines intersect in at most one point, and in the plane disjoint lines have the same direction. -/

namespace FourLineCrossings

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R30
open scoped Classical Finset BigOperators

abbrev Lines := AffineSubspace ℝ ℝ²

def Meets (L M : Lines) : Prop := ∃ z : ℝ², z ∈ L ∧ z ∈ M

theorem direction_one {S : Finset ℝ²} {L : Lines}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    Module.finrank ℝ L.direction = 1 := by
  obtain ⟨⟨a, _, b, _, hn, rfl⟩, _⟩ := h
  rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton]
  exact vsub_ne_zero.mpr hn

theorem points_nonempty {S : Finset ℝ²} {L : Lines}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (L : Set ℝ²).Nonempty := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := h
  exact ⟨a, left_mem_affineSpan_pair ..⟩

theorem same_direction {S : Finset ℝ²} {L M : Lines}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hM : M ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hm : ¬ Meets L M) :
    L.direction = M.direction := by
  let D := L.direction ⊔ M.direction
  have htop : D ≠ ⊤ := fun h => hm <|
    AffineSubspace.inter_nonempty_of_nonempty_of_sup_direction_eq_top
      (points_nonempty hL) (points_nonempty hM) h
  have rankD := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
  have dim : Module.finrank ℝ (⊤ : Submodule ℝ ℝ²) = 2 := by simp
  rw [dim] at rankD
  have lo : L.direction ≤ D := le_sup_left
  have hi : M.direction ≤ D := le_sup_right
  have e₁ := Submodule.eq_of_le_of_finrank_le lo (by have h := direction_one hL; omega)
  have e₂ := Submodule.eq_of_le_of_finrank_le hi (by have h := direction_one hM; omega)
  exact e₁.trans e₂.symm

theorem unique_intersection {S : Finset ℝ²} {L M : Lines}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hM : M ∈ linesWithPointsFor 4 (S : Set ℝ²)) (hn : L ≠ M)
    {w z : ℝ²} (hwL : w ∈ L) (hwM : w ∈ M) (hzL : z ∈ L) (hzM : z ∈ M) : w=z := by
  by_contra h
  exact hn ((line_through hL hwL hzL h).symm.trans (line_through hM hwM hzM h))

end FourLineCrossings

/- Counts of disjoint and concurrent four-point lines at a fixed four-point line. -/

namespace FourLineCrossings

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R30
open scoped Classical Finset BigOperators

noncomputable def pts (S : Finset ℝ²) (L : Lines) := S.filter (fun x => x ∈ L)
noncomputable def apart (B : Finset Lines) (L : Lines) := B.filter (fun M => ¬Meets L M)
noncomputable def pencil (B : Finset Lines) (L : Lines) (p : ℝ²) :=
  B.filter (fun M => M ≠ L ∧ p ∈ M)

theorem pack {α β : Type*} [DecidableEq β] {A : Finset α} {X : Finset β}
    {f : α → Finset β} {v : ℕ} (hd : (A : Set α).PairwiseDisjoint f)
    (hs : ∀ i ∈ A, f i ⊆ X) (hc : ∀ i ∈ A, (f i).card = v) :
    v*A.card ≤ X.card := by
  have hu : A.biUnion f ⊆ X := by
    intro t ht
    obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp ht
    exact hs i hi ht
  calc
    v*A.card = ∑ i ∈ A, (f i).card := by
      rw [Finset.sum_congr rfl hc,Finset.sum_const,smul_eq_mul,mul_comm]
    _ = (A.biUnion f).card := (Finset.card_biUnion hd).symm
    _ ≤ X.card := Finset.card_le_card hu

theorem outside_card {S : Finset ℝ²} {L : Lines}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S \ pts S L).card = S.card-4 := by
  have sub : pts S L ⊆ S := Finset.filter_subset ..
  rw [Finset.card_sdiff_of_subset sub, show (pts S L).card=4 from four_points hL]

theorem parallels_bound {S : Finset ℝ²} {B : Finset Lines}
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {L : Lines} (hl : L ∈ B) :
    4*(apart B L).card ≤ S.card-4 := by
  classical
  rw [← outside_card (hb L hl)]
  apply pack (f:=pts S)
  · intro M hm N hn hmn
    obtain ⟨hm,hmL⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn,hnL⟩ := Finset.mem_filter.mp hn
    refine Finset.disjoint_left.mpr fun z hmz hnz => ?_
    apply hmn
    apply (AffineSubspace.eq_iff_direction_eq_of_mem (Finset.mem_filter.mp hmz).2 (Finset.mem_filter.mp hnz).2).mpr
    exact (same_direction (hb L hl) (hb M hm) hmL).symm.trans (same_direction (hb L hl) (hb N hn) hnL)
  · intro M hM z hz
    obtain ⟨_,hM⟩ := Finset.mem_filter.mp hM
    obtain ⟨hS,hzM⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨hS,fun h => hM ⟨z,(Finset.mem_filter.mp h).2,hzM⟩⟩
  · intro M hM
    exact four_points (hb _ (Finset.mem_filter.mp hM).1)

theorem pencil_bound {S : Finset ℝ²} {B : Finset Lines}
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {L : Lines} (hl : L ∈ B)
    {p : ℝ²} (hp : p ∈ pts S L) : 3*(pencil B L p).card ≤ S.card-4 := by
  classical
  obtain ⟨hpS,hpL⟩ := Finset.mem_filter.mp hp
  rw [← outside_card (hb L hl)]
  apply pack (f:=fun M => (pts S M).erase p)
  · intro M hm N hn hmn
    obtain ⟨hm,_,hpM⟩ := Finset.mem_filter.mp hm
    obtain ⟨hn,_,hpN⟩ := Finset.mem_filter.mp hn
    refine Finset.disjoint_left.mpr fun z hmz hnz => ?_
    obtain ⟨hzp,hMz⟩ := Finset.mem_erase.mp hmz
    exact hzp (unique_intersection (hb M hm) (hb N hn) hmn
      (Finset.mem_filter.mp hMz).2 (Finset.mem_filter.mp (Finset.mem_erase.mp hnz).2).2 hpM hpN)
  · intro M hM z hz
    obtain ⟨hm,hml,hpM⟩ := Finset.mem_filter.mp hM
    obtain ⟨hzp,hMz⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzS,hzM⟩ := Finset.mem_filter.mp hMz
    apply Finset.mem_sdiff.mpr
    refine ⟨hzS,fun h => hzp (unique_intersection (hb M hm) (hb L hl) hml hzM (Finset.mem_filter.mp h).2 hpM hpL)⟩
  · intro M hM
    obtain ⟨hm,_,hpM⟩ := Finset.mem_filter.mp hM
    have hpin : p ∈ pts S M := Finset.mem_filter.mpr ⟨hpS,hpM⟩
    rw [Finset.card_erase_of_mem hpin,show (pts S M).card=4 from four_points (hb M hm)]

end FourLineCrossings

/- Crossings are indexed by ordered pairs of lines and grouped by their common point. -/

namespace FourLineCrossings

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R30
open scoped Classical Finset BigOperators

def OffPoint (S : Finset ℝ²) (lm : Lines × Lines) (z : ℝ²) : Prop :=
  z ∉ S ∧ z ∈ lm.1 ∧ z ∈ lm.2

noncomputable def crossings (S : Finset ℝ²) (B : Finset Lines) :=
  (B ×ˢ B).filter (fun lm => lm.1 ≠ lm.2 ∧ ∃ z, OffPoint S lm z)

noncomputable def meetPoint (S : Finset ℝ²) (lm : Lines × Lines) : ℝ² :=
  if h : ∃ z, OffPoint S lm z then h.choose else 0

theorem cross_data {S : Finset ℝ²} {B : Finset Lines} {lm : Lines × Lines}
    (h : lm ∈ crossings S B) :
    (lm.1 ∈ B ∧ lm.2 ∈ B) ∧ lm.1 ≠ lm.2 ∧ OffPoint S lm (meetPoint S lm) := by
  obtain ⟨hp,hn,hw⟩ := Finset.mem_filter.mp h
  exact ⟨Finset.mem_product.mp hp,hn,by simpa only [meetPoint,dif_pos hw] using hw.choose_spec⟩

theorem in_fiber {S : Finset ℝ²} {B : Finset Lines}
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {lm : Lines × Lines} (hc : lm ∈ crossings S B) {z : ℝ²} :
    (z ∈ lm.1 ∧ z ∈ lm.2) ↔ z = meetPoint S lm := by
  obtain ⟨⟨hl,hm⟩,hn,_,hgl,hgm⟩ := cross_data hc
  exact ⟨fun h => unique_intersection (hb _ hl) (hb _ hm) hn h.1 h.2 hgl hgm,
    fun h => h ▸ ⟨hgl,hgm⟩⟩

theorem cross_fibers {S : Finset ℝ²} {B : Finset Lines}
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {z : ℝ²} (hz : z ∉ S) :
    ((crossings S B).filter (fun lm => meetPoint S lm = z)) =
      (B.filter (fun L => z ∈ L)).offDiag := by
  classical
  ext lm
  constructor
  · intro h
    obtain ⟨hc,he⟩ := Finset.mem_filter.mp h
    obtain ⟨⟨hl,hm⟩,hn,_,hgl,hgm⟩ := cross_data hc
    rw [he] at hgl hgm
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hl,hgl⟩,Finset.mem_filter.mpr ⟨hm,hgm⟩,hn⟩
  · intro h
    obtain ⟨hl,hm,hn⟩ := Finset.mem_offDiag.mp h
    obtain ⟨hl,hzl⟩ := Finset.mem_filter.mp hl
    obtain ⟨hm,hzm⟩ := Finset.mem_filter.mp hm
    have hc : lm ∈ crossings S B := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hl,hm⟩,hn,⟨z,hz,hzl,hzm⟩⟩
    exact Finset.mem_filter.mpr ⟨hc,((in_fiber hb hc).mp ⟨hzl,hzm⟩).symm⟩

theorem row_bound {S : Finset ℝ²} {B : Finset Lines}
    (hb : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {L : Lines} (hl : L ∈ B) :
    12*B.card+64 ≤ 19*S.card+12*(B.filter (fun M => (L,M) ∈ crossings S B)).card := by
  classical
  let A := apart B L
  let U := (pts S L).biUnion (pencil B L)
  let C := B.filter (fun M => (L,M) ∈ crossings S B)
  have sub : B ⊆ insert L ((A ∪ U) ∪ C) := by
    intro M hm
    by_cases he : M=L
    · exact Finset.mem_insert.mpr (Or.inl he)
    apply Finset.mem_insert.mpr ∘ Or.inr
    by_cases hmeet : Meets L M
    · obtain ⟨z,hzl,hzm⟩ := hmeet
      by_cases hzS : z ∈ S
      · apply Finset.mem_union.mpr ∘ Or.inl ∘ Finset.mem_union.mpr ∘ Or.inr
        exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_filter.mpr ⟨hzS,hzl⟩,Finset.mem_filter.mpr ⟨hm,he,hzm⟩⟩
      · apply Finset.mem_union.mpr ∘ Or.inr
        exact Finset.mem_filter.mpr ⟨hm,Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hl,hm⟩,Ne.symm he,⟨z,hzS,hzl,hzm⟩⟩⟩
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hm,hmeet⟩))))
  have cover := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  have au := Finset.card_union_le A U
  have auc := Finset.card_union_le (A ∪ U) C
  have ac : 4*A.card ≤ S.card-4 := parallels_bound hb hl
  have uc : 3*U.card ≤ 4*(S.card-4) := calc
    3*U.card ≤ 3 * ∑ p ∈ pts S L, (pencil B L p).card :=
      Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ p ∈ pts S L, 3*(pencil B L p).card := Finset.mul_sum ..
    _ ≤ ∑ _ ∈ pts S L, (S.card-4) := Finset.sum_le_sum (fun p hp => pencil_bound hb hl hp)
    _ = 4*(S.card-4) := by rw [Finset.sum_const,show (pts S L).card=4 from four_points (hb L hl),smul_eq_mul]
  have sz : 4 ≤ S.card := by
    rw [← four_points (hb L hl)]
    exact Finset.card_le_card (Finset.filter_subset ..)
  change 12*B.card+64 ≤ 19*S.card+12*C.card
  omega

theorem completed : OMA.R_Erdos101_erdos_101_R30.H1 := by
  classical
  intro S B hb
  let X := crossings S B
  let g := meetPoint S
  let G := X.image g
  have hgs (z : ℝ²) (hz : z ∈ G) : z ∉ S := by
    obtain ⟨lm,hm,rfl⟩ := Finset.mem_image.mp hz
    exact (cross_data hm).2.2.1
  refine ⟨X,g,G,Finset.filter_subset ..,Finset.disjoint_left.mpr (fun z hz => hgs z hz),?_,?_,?_,?_⟩
  · intro lm hc
    exact ⟨(cross_data hc).2.1,Finset.mem_image_of_mem _ hc,fun _ => in_fiber hb hc⟩
  · exact fun _ hl => row_bound hb hl
  · intro z hz
    obtain ⟨lm,hm,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨⟨hL,hM⟩,hn,_,h1,h2⟩ := cross_data hm
    exact Finset.one_lt_card.mpr ⟨lm.1,Finset.mem_filter.mpr ⟨hL,h1⟩,lm.2,Finset.mem_filter.mpr ⟨hM,h2⟩,hn⟩
  · calc
      _ = ∑ z ∈ G, (X.filter (fun lm => g lm=z)).card := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [show X.filter (fun lm => g lm=z) = (B.filter (fun L => z ∈ L)).offDiag from cross_fibers hb (hgs z hz),
          Finset.offDiag_card,Nat.mul_sub_one]
      _ = X.card := (Finset.card_eq_sum_card_image g X).symm

end FourLineCrossings

-- Credit: @danielzagaynov
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R30.H1 := FourLineCrossings.completed
