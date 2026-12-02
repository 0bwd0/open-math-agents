import OMAStatements.S_mo_319686
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_319686.main := by
  intro S hS q hq hd hqS
  have h1 : q ∣ ∏ p ∈ S, p := Finset.dvd_prod_of_mem _ hqS
  have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
  exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
