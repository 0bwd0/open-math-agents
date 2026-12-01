import OMAStatements.S_mo_156993
import Mathlib

open OMA.S_mo_156993
private abbrev L := Set ℕ
private abbrev C := Coll ℕ L
private def pt (a : L) : C := ⟨{(0,a)}, by simp +contextual, by simp⟩
private abbrev P := Set.range pt
private theorem rigid (x y : P) (h : x ≤ y) : x = y := by
  rcases x with ⟨x, ⟨a, rfl⟩⟩
  rcases y with ⟨y, ⟨b, rfl⟩⟩
  change ({(0,b)} : Set (ℕ × L)) ⊆ {(0,a)} at h
  have e := h (Set.mem_singleton (0,b))
  simp at e
  subst b
  rfl
private theorem small (p : C) : p.val.Finite := by
  apply Set.finite_coe_iff.mp
  apply Cardinal.mk_lt_aleph0_iff.mp
  simpa using p.property.2
private def extend (p : C) (i : ℕ) (hi : i ∉ Prod.fst '' p.val) (a : L) : C :=
  ⟨insert (i,a) p.val, by
    intro j b c hb hc
    rcases hb with h | h <;> rcases hc with k | k
    · simpa using congrArg Prod.snd (h.trans k.symm)
    · cases h; exact (hi ⟨_, k, rfl⟩).elim
    · cases k; exact (hi ⟨_, h, rfl⟩).elim
    · exact p.property.1 _ _ _ h k,
   by
    have hf : (insert (i,a) p.val).Finite := (small p).insert _
    simpa [Cardinal.mk_nat] using (Cardinal.mk_lt_aleph0_iff.mpr hf.to_subtype)⟩
private theorem splitCond (p : C) : ∃ x y : C, x ≤ p ∧ y ≤ p ∧ ¬ Compatible x y := by
  obtain ⟨i,hi⟩ := ((small p).image Prod.fst).exists_notMem
  refine ⟨extend p i hi ∅, extend p i hi Set.univ, Set.subset_insert .., Set.subset_insert .., ?_⟩
  rintro ⟨z,h,k⟩
  have e := z.property.1 i ∅ Set.univ (h (Set.mem_insert ..)) (k (Set.mem_insert ..))
  exact Set.empty_ne_univ e

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156993.main) := by
  classical
  intro H
  have hcard : Cardinal.mk ℕ < Cardinal.mk L := by rw [Cardinal.mk_set]; exact Cardinal.cantor _
  have inj : Function.Injective pt := by
    intro a b h
    have e := congrArg Subtype.val h
    simpa [pt] using e
  let p : P := ⟨pt ∅, ⟨_,rfl⟩⟩
  have hc : ClosedBelow (Cardinal.mk ℕ) P := by
    intro I _ _ _ s hs
    cases isEmpty_or_nonempty I with
    | inl h => exact ⟨p,fun i => isEmptyElim i⟩
    | inr h =>
      obtain ⟨i⟩ := h
      refine ⟨s i,fun j => ?_⟩
      rcases le_total i j with hij|hji
      · exact (rigid _ _ (hs hij)).symm.le
      · exact hs hji
  obtain ⟨Q,inst,f,g,⟨_,hf,df⟩,⟨mg,hg,dg⟩⟩ := H ℕ L hcard P hc (Cardinal.mk_range_eq pt inj)
  obtain ⟨q,hq⟩ := dg (f p)
  obtain ⟨x,y,hx,hy,hn⟩ := splitCond q
  have aux : ∀ t : C, t ≤ q → f p ≤ g t := by
    intro t ht
    obtain ⟨a,ha⟩ := df (g t)
    obtain ⟨b,hba,hbp⟩ := hf a p ⟨f a,le_rfl,ha.trans ((mg ht).trans hq)⟩
    rwa [← rigid b a hba, rigid b p hbp] at ha
  exact hn (hg x y ⟨f p,aux x hx,aux y hy⟩)
