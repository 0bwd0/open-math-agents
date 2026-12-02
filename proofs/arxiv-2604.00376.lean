import OMAStatements.S_arxiv_2604_00376
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00376.main := by
  intro a ha0 ha1
  constructor
  · rw [EuclideanSpace.volume_ball_fin_three]
    have hp : 0 ≤ Real.pi * 4 / 3 := by positivity
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal hp]
    nlinarith [Real.pi_pos]
  · rintro R hR ⟨profile, flux, _, hfc, hf0, _, hd1, hd2, _, hbd⟩
    have hsub1 : Set.Icc (0:ℝ) 1 ⊆ Set.Icc 0 R := Set.Icc_subset_Icc le_rfl hR.le
    have hsub2 : Set.Icc (1:ℝ) R ⊆ Set.Icc 0 R := Set.Icc_subset_Icc zero_le_one le_rfl
    have hcont : ContinuousOn (fun r => flux r + r ^ 3 / 3) (Set.Icc 0 1) :=
      (hfc.mono hsub1).add (by fun_prop)
    have hder : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun r => flux r + r ^ 3 / 3) 0 x := by
      intro x hx
      have h3 := (hasDerivAt_pow 3 x).div_const 3
      have h4 : HasDerivAt (fun r => flux r + r ^ 3 / 3) (-(x ^ 2) + (3:ℕ) * x ^ (3 - 1) / 3) x :=
        (hd1 x hx).add h3
      convert h4 using 1
      norm_num
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun r => flux r + r ^ 3 / 3)
      (fun _ => (0:ℝ)) one_pos hcont hder
    have h1 : flux 1 = -1 / 3 := by
      simp only [sub_zero, div_one, hf0] at hc
      norm_num at hc
      linarith
    obtain ⟨c2, _, hc2⟩ := exists_hasDerivAt_eq_slope flux (fun _ => (0:ℝ)) hR
      (hfc.mono hsub2) hd2
    have hR1 : R - 1 ≠ 0 := by linarith
    have h2 : flux R = -1 / 3 := by
      have := hc2.symm
      rw [div_eq_zero_iff] at this
      rcases this with h | h
      · linarith
      · exact absurd h hR1
    rw [h2] at hbd
    have hRp : 0 < R := by linarith
    have hR2 : 0 < R ^ 2 := by positivity
    have hR10 : 0 < R ^ 10 := by positivity
    rw [abs_div, abs_of_pos hR2] at hbd
    norm_num at hbd
    have ha : a = R ^ 8 / 3 := by
      field_simp at hbd
      nlinarith [hbd]
    have h8 : 1 < R ^ 8 := one_lt_pow₀ hR (by norm_num)
    linarith
