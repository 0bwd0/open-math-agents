import OMAStatements.S_mo_287826
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_287826.main := by
  intro n hn C a b θ x A k
  let t := θ ⬝ᵥ x
  change a - Real.exp t • b - C x = 0 ↔ _
  constructor
  · intro h
    have hx : x = C.symm a - Real.exp t • C.symm b := by
      apply C.injective
      simpa using (sub_eq_zero.mp h).symm
    have ht : t = A - Real.exp t * k := by
      change θ ⬝ᵥ x = _
      conv_lhs => rw [hx, dotProduct_sub, dotProduct_smul]
      rfl
    have hwt : A - t = Real.exp t * k := by linarith [ht]
    refine ⟨A - t, ?_, ?_⟩
    · calc
        (A - t) * Real.exp (A - t) = (Real.exp t * k) * Real.exp (A - t) := by rw [hwt]
        _ = k * Real.exp A := by
          rw [Real.exp_sub]
          field_simp [Real.exp_ne_zero]
    · simpa using hx
  · rintro ⟨w, hw, hx⟩
    have hk : Real.exp (A - w) * k = w := by
      rw [Real.exp_sub]
      field_simp [Real.exp_ne_zero]
      linarith only [hw]
    have ht : t = A - w := by
      change θ ⬝ᵥ x = _
      rw [hx, dotProduct_sub, dotProduct_smul]
      change A - Real.exp (A - w) * k = _
      rw [hk]
    rw [ht, hx]
    simp
