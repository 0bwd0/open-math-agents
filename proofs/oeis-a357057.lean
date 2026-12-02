import OMAStatements.S_oeis_a357057
import Mathlib

theorem OMA.S_oeis_a357057.term_three : OMA.S_oeis_a357057.term 3 = 3 := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357057.main) := by
  rintro ⟨m, p, hmono, hrange, h⟩
  have hp0 : 3 ≤ p 0 := by
    have : p 0 ∈ Set.range p := ⟨0, rfl⟩
    rw [hrange] at this
    exact this.2
  have hlt : p 0 < p 1 := hmono (by norm_num)
  have key : OMA.S_oeis_a357057.term 3 = p 1 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := (h 1).1
      simpa [OMA.S_oeis_a357057.blockStart, OMA.S_oeis_a357057.primeStart] using this
    · have := (h 0).2.2 0 (by omega)
      simpa [OMA.S_oeis_a357057.blockStart, OMA.S_oeis_a357057.primeStart] using this
  rw [OMA.S_oeis_a357057.term_three] at key
  omega
