import OMAStatements.S_mo_460268
import Mathlib
open OMA.S_mo_460268
theorem OMA.solution : type_of% @OMA.S_mo_460268.main := by
  intro K G V _ _ _ _ π g
  have h (v : V) : permComm (π g).toEquiv (translation v) = translation (π g v - v) := by
    ext x
    change π g (v + (π g).symm (-v + x)) = (π g v - v) + x
    rw [map_add, LinearEquiv.apply_symm_apply, sub_eq_add_neg, add_assoc]
  refine ⟨h, ?_⟩
  let f : V →ₗ[K] V := (π g).toLinearMap - LinearMap.id
  have hr : Submodule.span K (Set.range (fun v : V => π g v - v)) = LinearMap.range f := by
    change Submodule.span K (↑(LinearMap.range f) : Set V) = _
    simp
  rw [hr]
  ext w
  constructor
  · rintro ⟨v, hv⟩
    rw [h] at hv
    have he := congrArg (fun t : Equiv.Perm V => t (0 : V)) hv
    exact ⟨v, by simpa [translation, f] using he⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v, h v⟩
