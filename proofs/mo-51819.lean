import OMAStatements.S_mo_51819
import Mathlib

open OMA.S_mo_51819

theorem OMA.solution : type_of% @OMA.S_mo_51819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ _ ⟨r, hr⟩
    have h (y z : L) : y ≤ z :=
      le_trans le_sup_right ((hr (r y z) y z).2 le_rfl)
    obtain ⟨a, b, hab⟩ := exists_pair_ne L
    exact hab (le_antisymm (h a b) (h b a))
  · refine ⟨fun y z => (!y) || z, ?_⟩
    decide
  · rintro ⟨r, hr⟩
    have h := (hr (r 0 0 + 1) 0 0).1 (by simp)
    omega
