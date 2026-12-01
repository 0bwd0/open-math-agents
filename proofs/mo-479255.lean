import OMAStatements.S_mo_479255
import Mathlib

open OMA.S_mo_479255

private theorem projections {p} {m : Fin p → ℕ} {E : Finset (Leg m)} (L : Lines E) :
    Function.Bijective (endpoint L) ↔ ∃ A B : Set (V E), Disjoint A B ∧ A ∪ B = Set.univ ∧
        Set.BijOn Prod.fst (L : Set (V E × V E)) A ∧ Set.BijOn Prod.snd (L : Set (V E × V E)) B := by
  constructor
  · rintro ⟨hi,hs⟩
    let S : Set (V E × V E) := L
    refine ⟨Prod.fst '' S, Prod.snd '' S, Set.disjoint_left.mpr ?_, ?_, ⟨Set.mapsTo_image _ _, ?_, Set.surjOn_image _ _⟩, ⟨Set.mapsTo_image _ _, ?_, Set.surjOn_image _ _⟩⟩
    · rintro v ⟨a,ha,rfl⟩ ⟨b,hb,h⟩
      have eq := hi (a₁ := (⟨a,ha⟩,false)) (a₂ := (⟨b,hb⟩,true)) h.symm
      cases eq
    · apply Set.eq_univ_of_forall
      intro v
      obtain ⟨⟨e,b⟩,rfl⟩ := hs v
      cases b
      · exact Or.inl ⟨_,e.property,rfl⟩
      · exact Or.inr ⟨_,e.property,rfl⟩
    · intro a ha b hb eq
      have h := @hi (⟨a,ha⟩,false) (⟨b,hb⟩,false) eq
      exact congrArg (fun z : L × Bool => z.1.val) h
    · intro a ha b hb eq
      have h := @hi (⟨a,ha⟩,true) (⟨b,hb⟩,true) eq
      exact congrArg (fun z : L × Bool => z.1.val) h
  · rintro ⟨A,B,hd,hu,hA,hB⟩
    constructor
    · rintro ⟨a,i⟩ ⟨b,j⟩ eq
      cases i <;> cases j
      · exact Prod.ext (Subtype.ext (hA.2.1 a.property b.property eq)) rfl
      · change a.val.1 = b.val.2 at eq
        exact False.elim (Set.disjoint_left.mp hd (hA.1 a.property) (eq.symm ▸ hB.1 b.property))
      · change a.val.2 = b.val.1 at eq
        exact False.elim (Set.disjoint_left.mp hd (hA.1 b.property) (eq ▸ hB.1 a.property))
      · exact Prod.ext (Subtype.ext (hB.2.1 a.property b.property eq)) rfl
    · intro v
      have hv : v ∈ A ∪ B := hu ▸ Set.mem_univ v
      rcases hv with h | h
      · obtain ⟨e,he,eq⟩ := hA.2.2 h
        exact ⟨(⟨e,he⟩,false),eq⟩
      · obtain ⟨e,he,eq⟩ := hB.2.2 h
        exact ⟨(⟨e,he⟩,true),eq⟩

theorem OMA.solution : type_of% @OMA.S_mo_479255.main := by
  constructor
  case right =>
    constructor
    · decide
    let a : V removed := ⟨⟨0,1⟩,by decide⟩
    let b : V removed := ⟨⟨1,1⟩,by decide⟩
    let c : V removed := ⟨⟨2,0⟩,by decide⟩
    let d : V removed := ⟨⟨2,1⟩,by decide⟩
    let L : Lines removed := {(a,c),(b,d)}
    refine ⟨L, ?_, ?_, ?_⟩
    · decide +revert
    · suffices h : ∀ (u v : L × Bool), endpoint L u = endpoint L v → u = v by exact fun {_ _} eq => h _ _ eq
      decide +revert
    · unfold Function.Surjective
      decide +revert
  classical
  intro p hp m hm E hV
  refine ⟨projections, ?_, ?_⟩
  · intro hg
    obtain ⟨a, _⟩ := hg.2.2 hV.some
    exact Finset.notMem_empty _ a.1.property
  intro bad
  have he : IsEmpty {L : Lines E // graph L} := by
    constructor
    rintro ⟨L, hL⟩
    let f := Equiv.ofBijective (endpoint L) hL.2
    have hc : L.card * 2 = Fintype.card (V E) := by
      simpa using Fintype.card_congr f
    rcases bad with ⟨t, ht⟩ | ⟨k, hk⟩
    · omega
    let g (v : {v : V E // v.val.1 = k}) : L := (f.symm v.val).1
    have hi : Function.Injective g := by
      intro x y hxy
      rcases ha : f.symm x.val with ⟨a,b⟩
      rcases hb : f.symm y.val with ⟨c,d⟩
      change (f.symm x.val).1 = (f.symm y.val).1 at hxy
      rw [ha,hb] at hxy
      change a = c at hxy
      subst c
      have hx : endpoint L (a,b) = x.val := by change f (a,b) = _; rw [← ha]; simp
      have hy : endpoint L (a,d) = y.val := by change f (a,d) = _; rw [← hb]; simp
      have h1 := x.property
      have h2 := y.property
      rw [← hx] at h1
      rw [← hy] at h2
      have hs := hL.1 a.val a.property
      cases b <;> cases d <;> simp [endpoint] at hx hy h1 h2 <;> first | exact Subtype.ext (hx.symm.trans hy) | omega
    have hle := Fintype.card_le_of_injective g hi
    rw [Fintype.card_coe] at hle
    omega
  refine ⟨he, ?_⟩
  intro w inst
  exact Fintype.sum_empty _
