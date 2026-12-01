import OMAStatements.S_mo_243647
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_243647
universe u
private def kon {X Y : Type u} (y : Y) : X ⟶ Y := TypeCat.ofHom (fun _ => y)
private theorem atPoint {X B R : Type u} {l r : R → B} {a b : X ⟶ B}
    (h : Factors (TypeCat.ofHom l) (TypeCat.ofHom r) a b) (x : X) : Rel l r (a x) (b x) := by
  obtain ⟨k, hk, hk'⟩ := h
  exact ⟨k x, ConcreteCategory.congr_hom hk x, ConcreteCategory.congr_hom hk' x⟩

theorem OMA.solution : type_of% @OMA.S_mo_243647.main := by
  classical
  constructor
  · intro C _ B R l r _
    constructor
    · intro h
      exact h _ _ pullback.condition
    · rintro ⟨m, hm, hn⟩ X f g w
      refine ⟨pullback.lift f g w ≫ m, ?_, ?_⟩
      · rw [Category.assoc, hm, pullback.lift_fst_assoc]
      · rw [Category.assoc, hn, pullback.lift_snd_assoc]
  · intro B R l r
    dsimp only
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨i, hi, hj⟩ a
      exact ⟨i a, ConcreteCategory.congr_hom hi a, ConcreteCategory.congr_hom hj a⟩
    · intro h
      choose k hk hg using h
      exact ⟨TypeCat.ofHom k, by ext a; exact hk a, by ext a; exact hg a⟩
    · rintro h a b c ⟨x, hx, hx'⟩ ⟨y, hy, hy'⟩
      obtain ⟨k, hk, hg⟩ := h (kon (X := PUnit) x) (kon y) (by ext; exact hx'.trans hy.symm)
      exact ⟨k PUnit.unit, (ConcreteCategory.congr_hom hk PUnit.unit).trans hx,
        (ConcreteCategory.congr_hom hg PUnit.unit).trans hy'⟩
    · intro h X f g w
      have hh (x : X) : Rel l r (l (f x)) (r (g x)) :=
        h _ (r (f x)) _ ⟨f x, rfl, rfl⟩ ⟨g x, (ConcreteCategory.congr_hom w x).symm, rfl⟩
      choose k hk hg using hh
      exact ⟨TypeCat.ofHom k, by ext x; exact hk x, by ext x; exact hg x⟩
    · intro h a b
      by_contra hn
      have he := h (kon (X := PUnit) a) (kon b) (kon (ULift.up true)) (kon (ULift.up false)) (by
        intro Y e hor
        ext y
        rcases hor with hf | hb
        · exact (hn (Or.inl (atPoint hf y))).elim
        · exact (hn (Or.inr (atPoint hb y))).elim)
      have hh : true = false := congrArg ULift.down (ConcreteCategory.congr_hom he PUnit.unit)
      contradiction
    · intro h X a b Z s t he
      ext x
      let e : PUnit ⟶ X := kon x
      have hf {a b : X ⟶ B} (hr : Rel l r (a x) (b x)) :
          Factors (TypeCat.ofHom l) (TypeCat.ofHom r) (e ≫ a) (e ≫ b) := by
        obtain ⟨z, hz, hz'⟩ := hr
        exact ⟨kon z, by ext; exact hz, by ext; exact hz'⟩
      exact ConcreteCategory.congr_hom (he e ((h (a x) (b x)).imp hf hf)) PUnit.unit
