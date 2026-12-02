import OMAStatements.S_mo_311517

open OMA.S_mo_311517

theorem OMA.solution : type_of% @OMA.S_mo_311517.main := by
  intro a b c d e f g _ _ _ _ _ _ L P Q _ y z
  constructor
  · rintro ⟨x, hx⟩
    unfold equation at hx ⊢
    unfold candidate
    let t := 2 * x + L y z
    have hdisc : (L y z) ^ 2 - 4 * P y * Q z = t * t := by
      dsimp [t]
      linear_combination -4 * hx
    rw [hdisc, Int.sqrt_eq, Int.natCast_natAbs]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, show t - L y z = x * 2 by dsimp [t]; ring]
      simpa using hx
    · rw [abs_of_nonpos h, show -t - L y z = (-L y z - x) * 2 by dsimp [t]; ring]
      rw [Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
      linear_combination hx
  · intro h
    exact ⟨_, h⟩
