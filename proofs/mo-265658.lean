import OMAStatements.S_mo_265658
import Mathlib
open OMA.S_mo_265658
private theorem chain {V : Type*} {G : SimpleGraph V} {z a b c : V} (h : linked G z a b) (k : linked G z b c) : linked G z a c := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  obtain ⟨u,v,hu,hv,huv⟩ := k
  have e : y = u := Subtype.ext (hy.trans hu.symm)
  subst u
  exact ⟨x,v,hx,hv,hxy.trans huv⟩
theorem OMA.solution : type_of% @OMA.S_mo_265658.main := by
  intro V _ _ G hG
  classical
  let B := blocks G
  let C := cuts G
  have hb (s : Finset V) : s ∈ B ↔ Maximal (coherent G) s := by simp [B, blocks]
  have hc (v : V) : v ∈ C ↔ cut G v := by simp [C, cuts]
  have cover (x : V) : ∃ s ∈ B, x ∈ s := by
    have hs : coherent G {x} := by
      intro a ha b hbb z haz hbz
      simp only [Finset.mem_singleton] at ha hbb
      subst a; subst b
      exact ⟨⟨x,haz⟩,⟨x,haz⟩,rfl,rfl,.refl _⟩
    obtain ⟨s,hle,hm⟩ := Finite.exists_le_maximal hs
    exact ⟨s,(hb s).2 hm,hle (Finset.mem_singleton_self _)⟩
  have uniq {s t : Finset V} (hs : s ∈ B) (ht : t ∈ B) {x : V} (hx : x ∈ s) (hy : x ∈ t) (hn : x ∉ C) : s = t := by
    have cross {p q : Finset V} (hp : coherent G p) (hq : coherent G q) (xp : x ∈ p) (xq : x ∈ q) {a b z : V} (ha : a ∈ p) (hb' : b ∈ q) (az : a ≠ z) (bz : b ≠ z) : linked G z a b := by
      by_cases e : x = z
      · subst z; by_contra h; exact hn ((hc x).2 ⟨a,b,az,bz,h⟩)
      · exact chain (hp a ha x xp z az e) (hq x xq b hb' z e bz)
    have H : coherent G (s ∪ t) := by
      intro a ha b hbb z az bz
      rcases Finset.mem_union.mp ha with ha|ha <;> rcases Finset.mem_union.mp hbb with hh|hh
      · exact ((hb s).1 hs).prop a ha b hh z az bz
      · exact cross ((hb s).1 hs).prop ((hb t).1 ht).prop hx hy ha hh az bz
      · exact cross ((hb t).1 ht).prop ((hb s).1 hs).prop hy hx ha hh az bz
      · exact ((hb t).1 ht).prop a ha b hh z az bz
    exact (((hb s).1 hs).eq_of_le H Finset.subset_union_left).trans (((hb t).1 ht).eq_of_le H Finset.subset_union_right).symm
  have hd : (↑B : Set (Finset V)).PairwiseDisjoint (fun s => s \ C) := by
    intro s hs t ht hne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne (uniq hs ht (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hx).2)
  have he : B.biUnion (fun s => s \ C) = Finset.univ \ C := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s,hs,hx,hn⟩; exact hn
    · intro hn; obtain ⟨s,hs,hx⟩ := cover x; exact ⟨s,hs,hx,hn⟩
  have H := Finset.card_biUnion hd
  rw [he] at H
  have K (s : Finset V) : (s \ C).card = s.card - (s ∩ C).card := by have := Finset.card_sdiff_add_card_inter s C; omega
  have J := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) C
  simp only [Finset.univ_inter, Finset.card_univ] at J
  change Fintype.card V = C.card + ∑ s ∈ B, (s.card - (s ∩ C).card)
  simp_rw [← K]
  rw [← H]
  omega
