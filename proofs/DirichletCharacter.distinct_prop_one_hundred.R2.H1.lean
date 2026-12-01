import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R2
-- Credit: @Oceanswave

/-!
For any Dirichlet character `χ`, set `o T = 0` when `N(T, 2T) = 0`, and
`o T = max 0 (1 - Nd(T, 2T) / N(T, 2T))` otherwise. Then `(1 - o T) * N(T, 2T) ≤ Nd(T, 2T)` holds
for all `T > 0`. From `(j - 1) * N(T, 2T) ≤ j * Nd(T, 2T)` for all sufficiently large `T`, we get
`j * ‖o T‖ ≤ 1` eventually for every `j : ℕ`, giving `o =o[atTop] 1`.
-/

theorem OMA.solution : OMA.R_DirichletCharacter_distinct_prop_one_hundred_R2.H1 := by
  intro M _ χ h
  let a : ℝ → ℕ := fun T => ZetaZeros.N (DirichletCharacter.LFunction χ) T (2 * T)
  let b : ℝ → ℕ := fun T => ZetaZeros.Nd (DirichletCharacter.LFunction χ) T (2 * T)
  let o : ℝ → ℝ := fun T => if a T = 0 then 0 else max 0 (1 - (b T : ℝ) / (a T : ℝ))
  refine ⟨o, Asymptotics.isLittleO_iff_nat_mul_le.mpr fun n => ?_, fun T _ => ?_⟩
  · cases n with
    | zero => exact Filter.Eventually.of_forall fun _ => by simp
    | succ m =>
      obtain ⟨T₀, hT₀⟩ := h (m + 1) (Nat.succ_pos m)
      rw [Filter.eventually_atTop]
      refine ⟨T₀, fun T hT => ?_⟩
      have hreal : (m : ℝ) * (a T : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (b T : ℝ) := by
        have hnat : (m + 1 - 1) * a T ≤ (m + 1) * b T := hT₀ T hT
        rw [Nat.add_sub_cancel] at hnat
        exact_mod_cast hnat
      by_cases ha : a T = 0
      · rw [show o T = 0 from if_pos ha, norm_zero, mul_zero, Pi.one_apply, norm_one]
        exact zero_le_one
      · have ha_pos : (0 : ℝ) < (a T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
        rw [show o T = max 0 (1 - (b T : ℝ) / (a T : ℝ)) from if_neg ha,
          Real.norm_of_nonneg (le_max_left 0 _), mul_max_of_nonneg _ _ (Nat.cast_nonneg _),
          mul_zero, Pi.one_apply, norm_one]
        refine max_le zero_le_one (le_of_mul_le_mul_right ?_ ha_pos)
        rw [mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ ha_pos.ne']
        push_cast at hreal ⊢
        have hdiff : ((m : ℝ) + 1) * ((a T : ℝ) - (b T : ℝ)) =
            (m : ℝ) * (a T : ℝ) + (a T : ℝ) - ((m : ℝ) + 1) * (b T : ℝ) := by ring
        linarith
  · change (1 - o T) * (a T : ℝ) ≤ (b T : ℝ)
    by_cases ha : a T = 0
    · rw [show o T = 0 from if_pos ha, ha, sub_zero, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · have ha_pos : (0 : ℝ) < (a T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
      have hmax : 1 - (b T : ℝ) / (a T : ℝ) ≤ o T := by
        rw [show o T = max 0 (1 - (b T : ℝ) / (a T : ℝ)) from if_neg ha]
        exact le_max_right _ _
      calc (1 - o T) * (a T : ℝ)
          ≤ (b T : ℝ) / (a T : ℝ) * (a T : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) ha_pos.le
        _ = (b T : ℝ) := div_mul_cancel₀ _ ha_pos.ne'
