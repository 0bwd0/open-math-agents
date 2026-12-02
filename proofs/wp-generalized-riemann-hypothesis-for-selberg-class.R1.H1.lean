import OMAReductions.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1

open Complex

theorem OMA.solution : OMA.R_wp_generalized_riemann_hypothesis_for_selberg_class_R1.H1 := by
  intro h_right a F hselb s hs0 hs1 hFs
  rcases lt_trichotomy s.re (1 / 2) with hs_lt | hs_eq | hs_gt
  · obtain ⟨k, Q, lam, mu, ω, hQ, hlam, hmu, _, hfe⟩ := hselb.2.2.2.1
    set w : ℂ := 1 - starRingEnd ℂ s
    have hw_re : w.re = 1 - s.re := by simp [w]
    have hw0 : 0 < w.re := by linarith
    have hw_half : 1 / 2 < w.re := by linarith
    have hw1 : w.re < 1 := by linarith
    have hsw : 1 - starRingEnd ℂ w = s := by simp [w]
    have hfe_w := hfe w hw0 hw1
    rw [hsw] at hfe_w
    dsimp only at hfe_w
    have hPhi_s : (Q : ℂ) ^ s * (∏ i : Fin k, Gamma (lam i * s + mu i)) * F s = 0 := by
      rw [hFs, mul_zero]
    rw [hPhi_s, map_zero, mul_zero] at hfe_w
    have hQ_ne : (Q : ℂ) ^ w ≠ 0 := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hQ.ne')]
      exact exp_ne_zero _
    have hprod_ne : (∏ i : Fin k, Gamma (lam i * w + mu i)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      refine Gamma_ne_zero fun m hm => ?_
      have hre := congrArg Complex.re hm
      have hpos : 0 < (lam i * w + mu i).re := by
        have h1 : 0 < lam i * w.re := mul_pos (hlam i) hw0
        have h2 : 0 ≤ (mu i).re := hmu i
        simpa using add_pos_of_pos_of_nonneg h1 h2
      have hnonpos : (- (m : ℂ)).re ≤ 0 := by simp
      linarith
    have hFw : F w = 0 := by
      rcases mul_eq_zero.mp hfe_w with hqprod | hFw
      · rcases mul_eq_zero.mp hqprod with hq0 | hp0
        · exact False.elim (hQ_ne hq0)
        · exact False.elim (hprod_ne hp0)
      · exact hFw
    exact False.elim (h_right a F hselb w hw_half hw1 hFw)
  · exact hs_eq
  · exact False.elim (h_right a F hselb s hs_gt hs1 hFs)
