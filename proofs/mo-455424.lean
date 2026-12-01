import OMAStatements.S_mo_455424
import Mathlib
open OMA.S_mo_455424
universe u
private theorem pg {A : Type u} (M : Model A) (j : Obj) (a : A) :
    put M j (OMA.S_mo_455424.get A j a) = M.op (enc j ∘ dec j) a := by
  cases j with
  | pt => exact (M.const a).symm
  | num => exact (M.ident a).symm
private theorem aid {A : Type u} (M : Model A) (i : Obj) (x : V A i) : action M i i id x = x := by
  cases i with
  | pt => rfl
  | num => exact M.ident x
private theorem acomp {A : Type u} (M : Model A) (i j k : Obj) (f : S i → S j) (g : S j → S k) (x : V A i) :
    action M i k (g ∘ f) x = action M j k g (action M i j f x) := by
  unfold action
  rw [pg, ← M.comp, ← M.comp]
  cases j <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_455424.main := by
  intro F m
  constructor
  · rintro ⟨hi,hc,⟨hu⟩,hp⟩
    letI := hu
    let M : Model (F .num) := {
      op := m .num .num
      ident := hi .num
      comp := hc .num .num .num
      zero := m .pt .num (enc .pt) default
      const := by
        intro a
        exact (hc .num .pt .num (dec .pt) (enc .pt) a).trans (congrArg (m .pt .num (enc .pt)) (Subsingleton.elim _ _))
      pair := hp }
    let e : ∀ i, F i ≃ V (F .num) i := fun i => match i with
      | .pt => Equiv.ofUnique _ PUnit
      | .num => Equiv.refl _
    refine ⟨F .num,M,e,?_⟩
    intro i j f x
    cases j with
    | pt => rfl
    | num =>
      cases i with
      | num => rfl
      | pt =>
        change m .pt .num f x = m .num .num (enc .num ∘ f ∘ dec .pt) (m .pt .num (enc .pt) default)
        rw [Subsingleton.elim x default]
        exact hc .pt .num .num (enc .pt) (enc .num ∘ f ∘ dec .pt) default
  · rintro ⟨A,M,e,h⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro i x
      apply (e i).injective
      rw [h, aid]
    · intro i j k f g x
      apply (e k).injective
      rw [h,h,h,acomp]
    · exact ⟨(show F .pt ≃ PUnit from e .pt).unique⟩
    · let E := (e .num).prodCongr (e .num)
      have H : (fun x => E (m .num .num l x, m .num .num r x)) =
          (fun a => (M.op l a, M.op r a)) ∘ (e .num) := by
        funext x
        exact Prod.ext (h _ _ _ _) (h _ _ _ _)
      apply (E.bijective.of_comp_iff' _).mp
      change Function.Bijective (fun x => E (m .num .num l x, m .num .num r x))
      rw [H]
      exact M.pair.comp (e .num).bijective
