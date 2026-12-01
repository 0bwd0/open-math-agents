import OMAStatements.S_mo_394998
import Mathlib
open CategoryTheory Opposite OMA.S_mo_394998
universe u v
variable {C : Type u} [Category.{v} C] {A B : C} (x : A ⟶ B) (U : Cᵒᵖ ⥤ Type v)
private theorem evalFac (t : principal x ⟶ U) {T : C} (k : T ⟶ A) :
  t.app (op T) ⟨k ≫ x,k,rfl⟩ = U.map k.op (atGenerator x U t) := by
  exact congrArg (fun f : (principal x).obj (op A) ⟶ U.obj (op T) => f ⟨x, 𝟙 A, Category.id_comp x⟩) (t.naturality k.op)
private theorem compat (t : principal x ⟶ U) : compatible x U (atGenerator x U t) := by
  intro T k l h
  rw [← evalFac, ← evalFac]; congr 1; exact Subtype.ext h
private noncomputable def makeNat (a : U.obj (op A)) (ha : compatible x U a) : principal x ⟶ U where
  app T := ↾fun h => U.map h.property.choose.op a
  naturality := by
    intro T V f
    ext h
    change U.map _ a = U.map f (U.map h.property.choose.op a)
    rw [← ConcreteCategory.comp_apply, ← U.map_comp]
    apply ha
    exact (((principal x).map f h).property.choose_spec).trans ((congrArg (fun k => f.unop ≫ k) h.property.choose_spec.symm).trans (Category.assoc f.unop h.property.choose x).symm)
private theorem evalMake (a : U.obj (op A)) (ha : compatible x U a) : atGenerator x U (makeNat x U a ha) = a := by
  let h : (principal x).obj (op A) := ⟨x,𝟙 A,Category.id_comp x⟩
  change U.map h.property.choose.op a = a
  rw [ha A h.property.choose (𝟙 A) (by simpa using h.property.choose_spec)]
  simp
private theorem injEval : Function.Injective (atGenerator x U) := by
  intro s t he
  ext T h
  obtain ⟨g,k,rfl⟩ := h
  exact (evalFac x U s k).trans ((congrArg (fun a => U.map k.op a) he).trans (evalFac x U t k).symm)
private theorem monoBij [Mono x] : Function.Bijective (atGenerator x U) := by
  refine ⟨injEval x U,fun a => ?_⟩
  have ha : compatible x U a := by intro T k l h; rw [(cancel_mono x).mp h]
  exact ⟨_,evalMake x U a ha⟩
theorem OMA.solution : type_of% @OMA.S_mo_394998.main := by
  intro C _ A B x U
  refine ⟨⟨{ toFun := fun t => ⟨_,compat x U t⟩, invFun := fun a => makeNat x U a.val a.property, left_inv := fun t => injEval x U (evalMake x U _ _), right_inv := fun a => Subtype.ext (evalMake x U _ _) }, fun _ => rfl⟩, ?_,fun _ => monoBij x U, monoBij _ U⟩
  intro b
  have h : compatible x U (U.map x.op b) := by
    intro T k l h
    simpa only [op_comp,U.map_comp,ConcreteCategory.comp_apply] using congrArg (fun f : T ⟶ B => U.map f.op b) h
  exact ⟨_,evalMake x U _ h⟩
