import OMAStatements.S_mo_434625
import Mathlib
open OMA.S_mo_434625

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434625.main) := by
  intro h
  let p : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let q : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let f : Equiv.Perm (Fin 4) := (Equiv.swap 0 3).trans (Equiv.swap 1 2)
  have hc : ∀ i j, i ≠ j → color p i j = color q (f i) (f j) := by decide +revert
  have he := (h 4 p q f hc).1
  have hv := DFunLike.congr_fun he (0 : Fin 4)
  exact (show p 0 ≠ q 0 by decide +revert) hv
