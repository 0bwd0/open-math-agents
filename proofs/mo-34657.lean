import OMAStatements.S_mo_34657
import Mathlib
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_34657.main := by
  intro L K _ _ F T ρ univ
  classical
  let m {A B : L} (f : A ⟶ B) : T A ⟶ T B :=
    (univ A (T B) ((F.map f.op).app (T B) (ρ B))).choose
  have spec {A B : L} (f : A ⟶ B) :
      (F.obj (op A)).map (m f) (ρ A) = (F.map f.op).app (T B) (ρ B) :=
    (univ A (T B) _).choose_spec.1
  have uniq {A B : L} (f : A ⟶ B) (g : T A ⟶ T B)
      (hg : (F.obj (op A)).map g (ρ A) = (F.map f.op).app (T B) (ρ B)) : g = m f :=
    (univ A (T B) _).choose_spec.2 g hg
  let U : L ⥤ K := {
    obj := T
    map := m
    map_id := fun A => (uniq (𝟙 A) (𝟙 (T A)) (by simp)).symm
    map_comp := fun {A B C} f g => (uniq (f ≫ g) (m f ≫ m g) (by
      rw [FunctorToTypes.map_comp_apply, spec f, ← (F.map f.op).naturality_apply (m g), spec g]
      simp)).symm }
  refine ⟨U, fun _ => rfl, ?_⟩
  intro A B f
  simpa [U] using spec f
