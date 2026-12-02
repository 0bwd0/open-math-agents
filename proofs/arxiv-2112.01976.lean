import OMAStatements.S_arxiv_2112_01976
import Mathlib

namespace OMA.S_arxiv_2112_01976

private lemma g_symm (p q t : ℝ) : g q p t = g p q t := by
  unfold g
  by_cases h : p = q
  · subst h; rfl
  · have h' : q ≠ p := Ne.symm h
    rw [if_neg h', if_neg h]
    have hne1 : p - q ≠ 0 := sub_ne_zero.2 h
    have hne2 : q - p ≠ 0 := sub_ne_zero.2 h'
    rw [div_eq_div_iff hne2 hne1]; ring

private lemma tau_symm {p q : ℝ} (hp : p < 0) (hq : q < 0) : τ q p = τ p q := by
  unfold τ
  by_cases h : p = q
  · subst h; rfl
  · have h' : q ≠ p := Ne.symm h
    rw [if_neg h', if_neg h]
    have hpq_pos : 0 < p / q := div_pos_of_neg_of_neg hp hq
    rw [show q / p = (p / q)⁻¹ by field_simp [hp.ne, hq.ne],
      Real.inv_rpow hpq_pos.le, ← Real.rpow_neg hpq_pos.le]
    congr 1
    have hne1 : q - p ≠ 0 := sub_ne_zero.2 h'
    have hne2 : p - q ≠ 0 := sub_ne_zero.2 h
    field_simp [hne1, hne2]
    ring

private lemma sign_eq_of_pos_neg_zero {x y : ℝ}
    (hpos : 0 < x ↔ 0 < y) (hneg : x < 0 ↔ y < 0) :
    SignType.sign x = SignType.sign y := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [sign_neg hx, sign_neg (hneg.1 hx)]
  · subst hx
    have hy : y = 0 := by
      rcases lt_trichotomy y 0 with h | h | h
      · exact absurd (hneg.2 h) (lt_irrefl 0)
      · exact h
      · exact absurd (hpos.2 h) (lt_irrefl 0)
    rw [hy]
  · rw [sign_pos hx, sign_pos (hpos.1 hx)]

private lemma case_eq {p : ℝ} (hp : p < 0) :
    (1 < τ p p ∧ IsMaxOn (g p p) (Set.Ioi 0) (τ p p)) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (g p p t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn (g p p) (Set.Ioo 0 (τ p p)) ∧ ConcaveOn ℝ (Set.Ioo 0 (τ p p)) (g p p)) := by
  have htau_eq : τ p p = Real.exp (-1 / p) := by simp [τ]
  have htau_gt1 : 1 < τ p p := by
    rw [htau_eq, Real.one_lt_exp_iff]
    exact div_pos_of_neg_of_neg (by norm_num) hp
  have hg_eq : ∀ t, g p p t = t ^ p * Real.log t := fun t => by simp [g]
  let g1 : ℝ → ℝ := fun t => t ^ (p - 1) * (p * Real.log t + 1)
  let g2 : ℝ → ℝ := fun t => t ^ (p - 2) * (p * (p - 1) * Real.log t + (2 * p - 1))
  have hd1 : ∀ t > 0, HasDerivAt (g p p) (g1 t) t := by
    intro t ht
    have h : HasDerivAt (fun x => x ^ p * Real.log x)
        (p * t ^ (p - 1) * Real.log t + t ^ p * t⁻¹) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).mul (Real.hasDerivAt_log ht.ne')
    have hfun : g p p = fun x => x ^ p * Real.log x := funext hg_eq
    rw [hfun]
    refine h.congr_deriv ?_
    have hpow : t ^ p * t⁻¹ = t ^ (p - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht, sub_eq_add_neg]
    dsimp [g1]; rw [hpow]; ring
  have hd2 : ∀ t > 0, HasDerivAt g1 (g2 t) t := by
    intro t ht
    have h1 : HasDerivAt (fun x => x ^ (p - 1)) ((p - 1) * t ^ (p - 1 - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have h2 : HasDerivAt (fun x => p * Real.log x + 1) (p * t⁻¹) t :=
      ((Real.hasDerivAt_log ht.ne').const_mul p).add_const 1
    refine (h1.mul h2).congr_deriv ?_
    have hpow1 : t ^ (p - 1 - 1) = t ^ (p - 2) := by congr 1; ring
    have hpow2 : t ^ (p - 1) * t⁻¹ = t ^ (p - 2) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; congr 1; ring
    dsimp [g2]; rw [hpow1]
    calc (p - 1) * t ^ (p - 2) * (p * Real.log t + 1) + t ^ (p - 1) * (p * t⁻¹)
        = (p - 1) * t ^ (p - 2) * (p * Real.log t + 1) + p * (t ^ (p - 1) * t⁻¹) := by ring
      _ = (p - 1) * t ^ (p - 2) * (p * Real.log t + 1) + p * t ^ (p - 2) := by rw [hpow2]
      _ = t ^ (p - 2) * (p * (p - 1) * Real.log t + (2 * p - 1)) := by ring
  have hderiv_eq : ∀ t > 0, deriv (g p p) t = g1 t := fun t ht => (hd1 t ht).deriv
  have hderiv2_eq : ∀ t > 0, HasDerivAt (deriv (g p p)) (g2 t) t := by
    intro t ht
    have hev : deriv (g p p) =ᶠ[nhds t] g1 :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds ht, hderiv_eq⟩
    exact (hd2 t ht).congr_of_eventuallyEq hev
  have hg1_pos : ∀ t ∈ Set.Ioo 0 (τ p p), 0 < g1 t := by
    intro t ht
    have hlog : Real.log t < -1 / p := by
      have : t < Real.exp (-1 / p) := htau_eq ▸ ht.2
      rwa [Real.log_lt_iff_lt_exp ht.1]
    have hlin : 0 < p * Real.log t + 1 := by
      have hmul : p * (-1 / p) < p * Real.log t := mul_lt_mul_of_neg_left hlog hp
      have hcancel : p * (-1 / p) = -1 := by field_simp [hp.ne]
      linarith
    exact mul_pos (Real.rpow_pos_of_pos ht.1 _) hlin
  have hg1_neg : ∀ t ∈ Set.Ioi (τ p p), g1 t < 0 := by
    intro t ht
    have ht0 : 0 < t := lt_trans (by linarith) ht
    have hlog : -1 / p < Real.log t := by
      have : Real.exp (-1 / p) < t := htau_eq ▸ ht
      rwa [Real.lt_log_iff_exp_lt ht0]
    have hlin : p * Real.log t + 1 < 0 := by
      have hmul : p * Real.log t < p * (-1 / p) := mul_lt_mul_of_neg_left hlog hp
      have hcancel : p * (-1 / p) = -1 := by field_simp [hp.ne]
      linarith
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht0 _) hlin
  have hg2_neg : ∀ t ∈ Set.Ioo 0 (τ p p), g2 t < 0 := by
    intro t ht
    have hlog : Real.log t < -1 / p := by
      have : t < Real.exp (-1 / p) := htau_eq ▸ ht.2
      rwa [Real.log_lt_iff_lt_exp ht.1]
    have hpp1 : 0 < p * (p - 1) := mul_pos_of_neg_of_neg hp (by linarith)
    have hlin : p * (p - 1) * Real.log t + (2 * p - 1) < 0 := by
      have hmul : p * (p - 1) * Real.log t < p * (p - 1) * (-1 / p) :=
        mul_lt_mul_of_pos_left hlog hpp1
      have hcancel : p * (p - 1) * (-1 / p) = -(p - 1) := by field_simp [hp.ne]
      linarith
    exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht.1 _) hlin
  have hcont_Ioi : ContinuousOn (g p p) (Set.Ioi 0) :=
    fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
  have hmono_Ioc : StrictMonoOn (g p p) (Set.Ioc 0 (τ p p)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (τ p p))
    · exact hcont_Ioi.mono (fun t ht => ht.1)
    · intro t ht
      rw [interior_Ioc] at ht
      rw [hderiv_eq t ht.1]
      exact hg1_pos t ht
  have hanti_Ici : StrictAntiOn (g p p) (Set.Ici (τ p p)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici (τ p p))
    · exact hcont_Ioi.mono (fun t ht => lt_of_lt_of_le (show (0 : ℝ) < τ p p by linarith) ht)
    · intro t ht
      rw [interior_Ici] at ht
      rw [hderiv_eq t (lt_trans (by linarith) ht)]
      exact hg1_neg t ht
  refine ⟨⟨htau_gt1, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    rcases le_total t (τ p p) with hle | hge
    · exact hmono_Ioc.monotoneOn ⟨ht, hle⟩ ⟨by linarith, le_rfl⟩ hle
    · exact hanti_Ici.antitoneOn Set.left_mem_Ici hge hge
  · intro t ht
    rw [hg_eq]
    have htp : 0 < t ^ p := Real.rpow_pos_of_pos ht p
    apply sign_eq_of_pos_neg_zero
    · rw [mul_pos_iff_of_pos_left htp, Real.log_pos_iff ht.le]; constructor <;> intro h <;> linarith
    · constructor
      · intro h
        have hlog : Real.log t < 0 := by nlinarith
        have : t < 1 := (Real.log_neg_iff ht).1 hlog
        linarith
      · intro h
        exact mul_neg_of_pos_of_neg htp ((Real.log_neg_iff ht).2 (by linarith))
  · exact hmono_Ioc.mono Set.Ioo_subset_Ioc_self
  · apply concaveOn_of_deriv2_nonpos' (convex_Ioo 0 (τ p p))
    · exact fun t ht => (hd1 t ht.1).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hderiv2_eq t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      change deriv (deriv (g p p)) t ≤ 0
      rw [(hderiv2_eq t ht.1).deriv]
      exact (hg2_neg t ht).le

private lemma case_lt {p q : ℝ} (hp : p < 0) (hq : q < 0) (hpq : p < q) :
    (1 < τ p q ∧ IsMaxOn (g p q) (Set.Ioi 0) (τ p q)) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (g p q t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn (g p q) (Set.Ioo 0 (τ p q)) ∧ ConcaveOn ℝ (Set.Ioo 0 (τ p q)) (g p q)) := by
  have hne : p ≠ q := hpq.ne
  have hqp : 0 < q - p := sub_pos.2 hpq
  have hpq_neg : p - q < 0 := sub_neg.2 hpq
  have hratio_gt1 : 1 < p / q := by rw [one_lt_div_of_neg hq]; exact hpq
  have htau_eq : τ p q = (p / q) ^ (1 / (q - p)) := by simp [τ, hne]
  have htau_gt1 : 1 < τ p q := by
    rw [htau_eq]
    exact Real.one_lt_rpow hratio_gt1 (by positivity)
  have htau_pow : τ p q ^ (q - p) = p / q := by
    rw [htau_eq, ← Real.rpow_mul (by linarith : 0 ≤ p / q), one_div_mul_cancel hqp.ne', Real.rpow_one]
  have hg_eq : ∀ t, g p q t = (t ^ p - t ^ q) / (p - q) := fun t => by simp [g, hne]
  let g1 : ℝ → ℝ := fun t => (p * t ^ (p - 1) - q * t ^ (q - 1)) / (p - q)
  let g2 : ℝ → ℝ := fun t => (p * (p - 1) * t ^ (p - 2) - q * (q - 1) * t ^ (q - 2)) / (p - q)
  have hd1 : ∀ t > 0, HasDerivAt (g p q) (g1 t) t := by
    intro t ht
    have hfun : g p q = fun x => (x ^ p - x ^ q) / (p - q) := funext hg_eq
    rw [hfun]
    have h := ((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht.ne')).sub
      (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht.ne'))).div_const (p - q)
    exact h
  have hd2 : ∀ t > 0, HasDerivAt g1 (g2 t) t := by
    intro t ht
    have h1 := ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')).const_mul p)
    have h2 := ((Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl ht.ne')).const_mul q)
    refine ((h1.sub h2).div_const (p - q)).congr_deriv ?_
    have hp2 : p - 1 - 1 = p - 2 := by ring
    have hq2 : q - 1 - 1 = q - 2 := by ring
    dsimp [g2]; rw [hp2, hq2]; ring
  have hderiv_eq : ∀ t > 0, deriv (g p q) t = g1 t := fun t ht => (hd1 t ht).deriv
  have hderiv2_eq : ∀ t > 0, HasDerivAt (deriv (g p q)) (g2 t) t := by
    intro t ht
    have hev : deriv (g p q) =ᶠ[nhds t] g1 :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds ht, hderiv_eq⟩
    exact (hd2 t ht).congr_of_eventuallyEq hev
  have hpow_fac : ∀ (t : ℝ), 0 < t → t ^ (q - 1) = t ^ (p - 1) * t ^ (q - p) := fun t ht => by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hpow_fac2 : ∀ (t : ℝ), 0 < t → t ^ (q - 2) = t ^ (p - 2) * t ^ (q - p) := fun t ht => by
    rw [← Real.rpow_add ht]; congr 1; ring
  have hg1_pos : ∀ t ∈ Set.Ioo 0 (τ p q), 0 < g1 t := by
    intro t ht
    have htp : t ^ (q - p) < p / q := by
      rw [← htau_pow]
      exact Real.rpow_lt_rpow ht.1.le ht.2 hqp
    have hnum : p * t ^ (p - 1) - q * t ^ (q - 1) < 0 := by
      rw [hpow_fac t ht.1]
      have hmul : q * (p / q) < q * t ^ (q - p) := mul_lt_mul_of_neg_left htp hq
      have hcancel : q * (p / q) = p := mul_div_cancel₀ p hq.ne
      have hdiff : p - q * t ^ (q - p) < 0 := by linarith
      have : p * t ^ (p - 1) - q * (t ^ (p - 1) * t ^ (q - p)) =
          t ^ (p - 1) * (p - q * t ^ (q - p)) := by ring
      rw [this]
      exact mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos ht.1 _) hdiff
    exact div_pos_of_neg_of_neg hnum hpq_neg
  have hg1_neg : ∀ t ∈ Set.Ioi (τ p q), g1 t < 0 := by
    intro t ht
    have ht0 : 0 < t := lt_trans (by linarith) ht
    have htp : p / q < t ^ (q - p) := by
      rw [← htau_pow]
      exact Real.rpow_lt_rpow (by linarith) ht hqp
    have hnum : 0 < p * t ^ (p - 1) - q * t ^ (q - 1) := by
      rw [hpow_fac t ht0]
      have hmul : q * t ^ (q - p) < q * (p / q) := mul_lt_mul_of_neg_left htp hq
      have hcancel : q * (p / q) = p := mul_div_cancel₀ p hq.ne
      have hdiff : 0 < p - q * t ^ (q - p) := by linarith
      have : p * t ^ (p - 1) - q * (t ^ (p - 1) * t ^ (q - p)) =
          t ^ (p - 1) * (p - q * t ^ (q - p)) := by ring
      rw [this]
      exact mul_pos (Real.rpow_pos_of_pos ht0 _) hdiff
    exact div_neg_of_pos_of_neg hnum hpq_neg
  have hg2_neg : ∀ t ∈ Set.Ioo 0 (τ p q), g2 t < 0 := by
    intro t ht
    have htp : t ^ (q - p) < p / q := by
      rw [← htau_pow]
      exact Real.rpow_lt_rpow ht.1.le ht.2 hqp
    have hnum : 0 < p * (p - 1) * t ^ (p - 2) - q * (q - 1) * t ^ (q - 2) := by
      rw [hpow_fac2 t ht.1]
      have hqq1 : 0 < q * (q - 1) := mul_pos_of_neg_of_neg hq (by linarith)
      have h1 : q * (q - 1) * t ^ (q - p) < q * (q - 1) * (p / q) :=
        mul_lt_mul_of_pos_left htp hqq1
      have hcancel : q * (q - 1) * (p / q) = p * (q - 1) := by field_simp [hq.ne]
      have h2 : p * (q - 1) < p * (p - 1) := mul_lt_mul_of_neg_left (by linarith) hp
      have hdiff : 0 < p * (p - 1) - q * (q - 1) * t ^ (q - p) := by linarith
      have : p * (p - 1) * t ^ (p - 2) - q * (q - 1) * (t ^ (p - 2) * t ^ (q - p)) =
          t ^ (p - 2) * (p * (p - 1) - q * (q - 1) * t ^ (q - p)) := by ring
      rw [this]
      exact mul_pos (Real.rpow_pos_of_pos ht.1 _) hdiff
    exact div_neg_of_pos_of_neg hnum hpq_neg
  have hcont_Ioi : ContinuousOn (g p q) (Set.Ioi 0) :=
    fun t ht => (hd1 t ht).continuousAt.continuousWithinAt
  have hmono_Ioc : StrictMonoOn (g p q) (Set.Ioc 0 (τ p q)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (τ p q))
    · exact hcont_Ioi.mono (fun t ht => ht.1)
    · intro t ht
      rw [interior_Ioc] at ht
      rw [hderiv_eq t ht.1]
      exact hg1_pos t ht
  have hanti_Ici : StrictAntiOn (g p q) (Set.Ici (τ p q)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici (τ p q))
    · exact hcont_Ioi.mono (fun t ht => lt_of_lt_of_le (show (0 : ℝ) < τ p q by linarith) ht)
    · intro t ht
      rw [interior_Ici] at ht
      rw [hderiv_eq t (lt_trans (by linarith) ht)]
      exact hg1_neg t ht
  refine ⟨⟨htau_gt1, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    rcases le_total t (τ p q) with hle | hge
    · exact hmono_Ioc.monotoneOn ⟨ht, hle⟩ ⟨by linarith, le_rfl⟩ hle
    · exact hanti_Ici.antitoneOn Set.left_mem_Ici hge hge
  · intro t ht
    rw [hg_eq]
    apply sign_eq_of_pos_neg_zero
    · constructor
      · intro h
        have hlt : t ^ p < t ^ q := by
          have : t ^ p - t ^ q < 0 := by
            by_contra hnn; push Not at hnn
            have := div_nonpos_of_nonneg_of_nonpos hnn hpq_neg.le
            linarith
          linarith
        by_contra hle; push Not at hle
        have : t ^ q ≤ t ^ p := Real.rpow_le_rpow_of_exponent_ge ht (by linarith) hpq.le
        linarith
      · intro h
        exact div_pos_of_neg_of_neg (sub_neg.2 (Real.rpow_lt_rpow_of_exponent_lt (by linarith) hpq)) hpq_neg
    · constructor
      · intro h
        have hgt : t ^ q < t ^ p := by
          have : 0 < t ^ p - t ^ q := by
            by_contra hnp; push Not at hnp
            have := div_nonneg_of_nonpos hnp hpq_neg.le
            linarith
          linarith
        by_contra hge; push Not at hge
        have : t ^ p ≤ t ^ q := Real.rpow_le_rpow_of_exponent_le (by linarith) hpq.le
        linarith
      · intro h
        exact div_neg_of_pos_of_neg (sub_pos.2 (Real.rpow_lt_rpow_of_exponent_gt ht (by linarith) hpq)) hpq_neg
  · exact hmono_Ioc.mono Set.Ioo_subset_Ioc_self
  · apply concaveOn_of_deriv2_nonpos' (convex_Ioo 0 (τ p q))
    · exact fun t ht => (hd1 t ht.1).differentiableAt.differentiableWithinAt
    · exact fun t ht => (hderiv2_eq t ht.1).differentiableAt.differentiableWithinAt
    · intro t ht
      change deriv (deriv (g p q)) t ≤ 0
      rw [(hderiv2_eq t ht.1).deriv]
      exact (hg2_neg t ht).le

private theorem main_proof : ∀ p q : ℝ, p < 0 → q < 0 →
    (1 < τ p q ∧ IsMaxOn (g p q) (Set.Ioi 0) (τ p q)) ∧
    (∀ t : ℝ, 0 < t → SignType.sign (g p q t) = SignType.sign (t - 1)) ∧
    (StrictMonoOn (g p q) (Set.Ioo 0 (τ p q)) ∧ ConcaveOn ℝ (Set.Ioo 0 (τ p q)) (g p q)) := by
  intro p q hp hq
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact case_lt hp hq hlt
  · exact case_eq hp
  · have h := case_lt hq hp hgt
    have hg : g q p = g p q := funext (g_symm p q)
    have htau : τ q p = τ p q := tau_symm hp hq
    rwa [hg, htau] at h

end OMA.S_arxiv_2112_01976

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_01976.main := OMA.S_arxiv_2112_01976.main_proof
