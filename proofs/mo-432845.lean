import OMAStatements.S_mo_432845
import Mathlib

open OMA.S_mo_432845

theorem OMA.solution : type_of% @OMA.S_mo_432845.main := by
  have crit {U I : Type} {X : I → Type} (f : ∀ i, X i → U) :
      SingletonRefinement f ↔ ∃ i, Function.Surjective (f i) := by
    constructor
    · rintro ⟨J, Y, g, surj, i, h, eq⟩
      refine ⟨i, fun u => ?_⟩
      obtain ⟨p, hp⟩ := surj u
      exact ⟨h p, (congrFun eq p).symm.trans hp⟩
    · rintro ⟨i, hi⟩
      refine ⟨Fin 1, fun _ => X i, fun _ => f i, ?_, i, fun p => p.2, rfl⟩
      intro u
      obtain ⟨x, hx⟩ := hi u
      exact ⟨⟨0, x⟩, hx⟩
  refine ⟨fun f => crit f, fun i => ⟨⟨i, 0⟩, rfl⟩, ?_⟩
  intro href
  obtain ⟨i, hi⟩ := (crit _).mp href
  obtain ⟨_, h0⟩ := hi 0
  obtain ⟨_, h1⟩ := hi 1
  exact (by decide : (0 : Fin 2) ≠ 1) (h0.symm.trans h1)
