import OMAStatements.S_mo_466573
import Mathlib
open OMA.S_mo_466573
private theorem posMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) {x : A} (h : Pos x) : Pos (e x) := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨e y, by rw [map_mul, StarHomClass.map_star]⟩
private theorem belowMap {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) {x y : A} (h : Below x y) : Below (e x) (e y) := by
  unfold Below at *
  simpa using posMap e h

theorem OMA.solution : type_of% @OMA.S_mo_466573.main := by
  intro N M _ _ _ _ e w hw
  obtain ⟨h1,hp,hn⟩ := hw
  refine ⟨by simpa using h1, fun x hx => hp _ (posMap e hx), ?_⟩
  intro s a hs ps ds ub least
  have h := hn (e '' s) (e a) (hs.image e) (by
    rintro _ ⟨x,hx,rfl⟩
    exact posMap e (ps x hx)) (by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,hxz,hyz⟩ := ds x hx y hy
    exact ⟨e z, ⟨z,hz,rfl⟩, belowMap e hxz, belowMap e hyz⟩) (by
    rintro _ ⟨x,hx,rfl⟩
    exact belowMap e (ub x hx)) (by
    intro b hb
    have hh := least (e.symm b) (by
      intro x hx
      simpa using belowMap e.symm (hb (e x) ⟨x,hx,rfl⟩))
    simpa using belowMap e hh)
  rw [Set.image_image] at h
  exact h
