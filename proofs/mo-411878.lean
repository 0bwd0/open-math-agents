import OMAStatements.S_mo_411878

open OMA.S_mo_411878

theorem OMA.solution : type_of% @OMA.S_mo_411878.main := by
  intro a b A B hab ha hb hA hB
  have h (n : ℕ) : ((B n).1+(B n).2-(A n).1-(A n).2) % 2 = 1 := by
    induction n with
    | zero => simpa [ha,hb]
    | succ n ih =>
      rcases hA n with h₁|h₁|h₁|h₁ <;> rcases hB n with h₂|h₂|h₂|h₂ <;>
        rw [h₁,h₂] <;> dsimp only <;> omega
  intro n he
  have hn := h n
  rw [he] at hn
  omega
