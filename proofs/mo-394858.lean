import OMAStatements.S_mo_394858
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394858.main) := by
  intro h
  have li : LinearIndependent ℚ ![Real.sqrt 2, Real.sqrt 2 + 1] := by
    apply LinearIndependent.pair_iff.mpr
    intro s t e
    simp only [Rat.smul_def] at e
    have z : s + t = 0 := by
      by_contra hn
      apply irrational_sqrt_two
      refine ⟨-t / (s+t), ?_⟩
      push_cast
      apply (div_eq_iff (by exact_mod_cast hn : (s : ℝ) + t ≠ 0)).mpr
      linarith only [e]
    have zr : (s : ℝ) + t = 0 := by exact_mod_cast z
    have tr : (t : ℝ) = 0 := by linear_combination e - Real.sqrt 2 * zr
    have tt : t = 0 := by exact_mod_cast tr
    exact ⟨by simpa [tt] using z, tt⟩
  have alg : IsAlgebraic ℚ (Real.sqrt 2) := by
    apply isAlgebraic_iff_isIntegral.mpr
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [Real.sq_sqrt (by norm_num)]
    exact isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := 2)
  have fin := h 2 (by decide) ![Real.sqrt 2, Real.sqrt 2 + 1] li (by
    intro i; fin_cases i
    · exact alg
    · exact alg.add (isAlgebraic_iff_isIntegral.mpr isIntegral_one)) (1/4) (by norm_num)
  let f : ℚ → Fin 2 → ℚ := fun k => ![k,k+1]
  have inf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_sqrt_two
  apply (inf.image (f := f) (fun x _ y _ e => congrFun e 0)).not_finite
  apply fin.subset
  rintro _ ⟨k,hk,rfl⟩
  change |Real.sqrt 2 - (k : ℝ)| < 1 / (k.den : ℝ)^2 at hk
  refine ⟨k.den,k.den_pos, ![k.num,k.num + (k.den : ℤ)], ?_⟩
  have hd : (1 : ℝ) ≤ k.den := by exact_mod_cast k.den_pos
  have b : |Real.sqrt 2 - (k : ℝ)| ≤ 1 / (k.den : ℝ) ^ (1 + 1 / ((2 : ℕ) : ℝ) + 1/4) := by
    apply hk.le.trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hd
    norm_num
  have rep : k = (k.num : ℚ) / k.den := by simpa using (Rat.cast_def (K := ℚ) k)
  intro i
  fin_cases i
  · exact ⟨rep,b⟩
  · change k+1 = ((k.num + (k.den : ℤ) : ℤ) : ℚ) / k.den ∧ _
    constructor
    · push_cast
      rw [add_div, div_self (by exact_mod_cast k.den_nz : (k.den : ℚ) ≠ 0), ← rep]
    · simpa [f] using b
