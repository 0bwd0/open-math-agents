import OMAStatements.S_mo_402224
import Mathlib

open OMA.S_mo_402224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402224.main) := by
  intro H
  let p : Weyl 3 := Equiv.swap 0 1
  have hp : p * p = 1 := Equiv.swap_mul_self _ _
  have hs : ∀ α ∈ simple 3, act p (act p α) = α := by
    intro α hα
    funext i
    simp [act, p]
  obtain ⟨e⟩ := H 3 (by decide) p p hp hs
  let f : Weyl 3 → Weyl 3 := fun g => (e.symm g).val
  have hi : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hi (Equiv.swap 1 2)
  have hmem := (e.symm x).property
  change f x ∈ Subgroup.centralizer ({p} : Set (Weyl 3)) at hmem
  rw [hx] at hmem
  have hc := Subgroup.mem_centralizer_iff.mp hmem p (Set.mem_singleton p)
  have he := DFunLike.congr_fun hc (0 : Fin 3)
  revert he
  decide
