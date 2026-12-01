import OMAStatements.S_mo_228786
import Mathlib
open OMA.S_mo_228786

theorem OMA.solution : type_of% @OMA.S_mo_228786.main := by
  intro E _ _ _ _ _ J _ f hf hlat hk
  subst J
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! h
    exact hf (LinearMap.ext h)
  have sur : Function.Surjective f := fun r => ⟨(r / f v) • v, by simp [smul_eq_mul, hv]⟩
  let g := f.quotKerEquivOfSurjective sur
  have val (x : E) : g (f.ker.mkQ x) = f x := rfl
  have cmp (a b : E ⧸ f.ker) : qLE f.ker a b ↔ g a ≤ g b := by
    constructor
    · rintro ⟨x,y,rfl,rfl,h⟩
      have H := hlat x y
      rw [sup_eq_right.mpr h] at H
      exact sup_eq_right.mp H.symm
    · obtain ⟨x,rfl⟩ := f.ker.mkQ_surjective a
      obtain ⟨y,rfl⟩ := f.ker.mkQ_surjective b
      intro h
      change f x ≤ f y at h
      refine ⟨x,x ⊔ y,rfl,g.injective ?_,le_sup_left⟩
      rw [val,val,hlat,sup_eq_right.mpr h]
  intro S hn hb
  obtain ⟨b,hb⟩ := hb
  have B : BddAbove (g '' S) := ⟨g b, by rintro _ ⟨a,ha,rfl⟩; exact (cmp _ _).1 (hb a ha)⟩
  refine ⟨g.symm (sSup (g '' S)), ?_, ?_⟩
  · intro a ha
    apply (cmp _ _).2
    rw [g.apply_symm_apply]
    exact le_csSup B ⟨a,ha,rfl⟩
  · intro d hd
    apply (cmp _ _).2
    rw [g.apply_symm_apply]
    exact csSup_le (hn.image _) (by rintro _ ⟨a,ha,rfl⟩; exact (cmp _ _).1 (hd a ha))
