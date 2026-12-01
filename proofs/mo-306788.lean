import OMAStatements.S_mo_306788
import Mathlib
open OMA.S_mo_306788
private theorem qeq {R : Type*} [CommRing R] (I : Ideal R) (x y : R) :
    Ideal.Quotient.mk I x = Ideal.Quotient.mk I y ↔ x - y ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
theorem OMA.solution : type_of% @OMA.S_mo_306788.main := by
  intro R _ I J
  constructor
  · intro u v
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
    intro h
    apply (qeq _ _ _).2
    exact ⟨(qeq I x y).1 (congrArg Prod.fst h), (qeq J x y).1 (congrArg Prod.snd h)⟩
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk (I ⊔ J) x - Ideal.Quotient.mk (I ⊔ J) y = 0 ↔ _
    rw [sub_eq_zero, qeq, Submodule.mem_sup]
    constructor
    · rintro ⟨a,ha,b,hb,hab⟩
      refine ⟨Ideal.Quotient.mk (I ⊓ J) (x-a), Prod.ext ((qeq I _ _).2 ?_) ((qeq J _ _).2 ?_)⟩
      · simpa using I.neg_mem ha
      · have he : x-a-y=b := by linear_combination -hab
        simpa [he] using hb
    · rintro ⟨w,hw⟩
      obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective w
      exact ⟨x-z,(qeq I _ _).1 (congrArg Prod.fst hw).symm,z-y,(qeq J _ _).1 (congrArg Prod.snd hw),by abel⟩
  · intro u
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨(Ideal.Quotient.mk I x, Ideal.Quotient.mk J 0), ?_⟩
    change Ideal.Quotient.mk (I ⊔ J) x - Ideal.Quotient.mk (I ⊔ J) 0 = _
    simp
