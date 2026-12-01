import OMAStatements.S_mo_132793
import Mathlib

open OMA.S_mo_132793

theorem OMA.solution : type_of% @OMA.S_mo_132793.main := by
  intro α
  constructor
  · intro G L
    constructor
    · intro h p hp w hw
      exact (h hw) p hp
    · intro h w hw p hp
      exact (h hp) w hw
  · intro L
    ext v
    change (∀ p ∈ restrictions (OrderDual.toDual L), ¬ List.IsInfix p v) ↔ ∃ w ∈ L, List.IsInfix v w
    constructor
    · intro h
      by_contra hn
      have hv : v ∈ restrictions (OrderDual.toDual L) := fun w hw hi => hn ⟨w, hw, hi⟩
      exact h v hv (List.infix_refl v)
    · rintro ⟨w, hw, hi⟩ p hp hv
      exact hp w hw (hv.trans hi)
