import OMAStatements.S_mo_481541
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_481541.main := by
  intro A B C _ _ _ _ he i q _ _ hq
  obtain ⟨e⟩ := he
  let j := e.symm.toLinearMap.comp (LinearMap.inr ℤ A C)
  let p := (LinearMap.snd ℤ A C).comp e.toLinearMap
  have hp : p.comp j = LinearMap.id := by
    apply LinearMap.ext
    intro c
    simp [p, j]
  letI : Module.Projective ℤ C := Module.Projective.of_split j p hp
  exact Module.projective_lifting_property q LinearMap.id hq
