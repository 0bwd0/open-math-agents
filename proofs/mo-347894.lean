import OMAStatements.S_mo_347894

open OMA.S_mo_347894 Finset MeasureTheory Set
open scoped BigOperators

namespace DirichletMinimax

private theorem original_degeneracy (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (hi : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hz : (∫ x, f x ∂μ) = 0) : f =ᵐ[μ] 0 :=
  (integral_eq_zero_iff_of_nonneg_ae hn hi).1 hz

private theorem cases_three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem linear_weights {w : Fin 3 → ℝ} (hw : admissible w) :
    w 0+w 1+w 2=1 := by
  simpa [Fin.sum_univ_three] using hw.2

private theorem kernel_properties (w : Fin 3 → ℝ) (hw : admissible w) :
    (∀ i j, 0 ≤ kernel w i j ∧ kernel w i j=kernel w j i) ∧
    (∀ i, (∑ j, kernel w i j) ≤ 1) ∧ squaredMass w ≤ 1 := by
  have h0 := hw.1 0
  have h1 := hw.1 1
  have h2 := hw.1 2
  have hsum := linear_weights hw
  refine ⟨?_,?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [kernel, hw.1]
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three,kernel] <;> linarith
  · simp [squaredMass,Fin.sum_univ_three]
    have h0' : w 0 ≤ 1 := by linarith
    have h1' : w 1 ≤ 1 := by linarith
    have h2' : w 2 ≤ 1 := by linarith
    nlinarith only [hsum, mul_nonneg h0 (sub_nonneg.2 h0'),
      mul_nonneg h1 (sub_nonneg.2 h1'), mul_nonneg h2 (sub_nonneg.2 h2')]

private theorem mass_pos (f : Fin 3 → ℝ) (hf : centered f) : 0 < squaredMass f := by
  obtain ⟨i,hi⟩ := Function.ne_iff.1 hf.2
  exact (sq_pos_of_ne_zero hi).trans_le
    (single_le_sum (f := fun j => (f j)^2) (fun j _ => sq_nonneg _) (mem_univ i))

private theorem quotient_formula (w f : Fin 3 → ℝ) :
    quotient w f =
      (2*(w 0*(f 0-f 1)^2+w 1*(f 0-f 2)^2+w 2*(f 1-f 2)^2))/squaredMass f := by
  unfold quotient
  have h :
      (∑ i, ∑ j, (1/3:ℝ)*kernel w i j*(f i-f j)^2) =
      (1/3:ℝ)*(2*(w 0*(f 0-f 1)^2+w 1*(f 0-f 2)^2+w 2*(f 1-f 2)^2)) := by
    simp [Fin.sum_univ_three,kernel]
    ring
  rw [h, mul_div_mul_left _ _ (by norm_num : (1/3:ℝ) ≠ 0)]

private theorem total_differences (f : Fin 3 → ℝ) (hf : centered f) :
    (f 0-f 1)^2+(f 0-f 2)^2+(f 1-f 2)^2 = 3*squaredMass f := by
  have h : f 0+f 1+f 2=0 := by simpa [Fin.sum_univ_three] using hf.1
  simp [squaredMass,Fin.sum_univ_three]
  nlinarith only [congrArg (fun x : ℝ => x^2) h]

private theorem uniform_value :
    admissible uniform ∧ ∀ f, centered f → quotient uniform f = 2 := by
  constructor
  · constructor
    · intro i; norm_num [uniform]
    · norm_num [Fin.sum_univ_three,uniform]
  · intro f hf
    rw [quotient_formula]
    apply (div_eq_iff (mass_pos f hf).ne').2
    simp [uniform]
    nlinarith only [total_differences f hf]

private theorem last_witness_entry : witness 2 2 = 1 := rfl

private theorem witnesses_centered (e : Fin 3) : centered (witness e) := by
  constructor
  · rcases cases_three e with h | h | h <;> subst e <;>
      simp only [Fin.sum_univ_three,last_witness_entry] <;> norm_num [witness]
  · intro h
    have hval := congrFun h 0
    rcases cases_three e with h | h | h <;> subst e <;> norm_num [witness] at hval

private theorem witness_value (w : Fin 3 → ℝ) (hw : admissible w) (e : Fin 3) :
    quotient w (witness e) = 3*(1-w e) := by
  have h := linear_weights hw
  rw [quotient_formula]
  rcases cases_three e with he | he | he <;> subst e <;>
    simp only [squaredMass,Fin.sum_univ_three,last_witness_entry] <;> norm_num [witness] <;> linarith

private theorem mixed_value (w : Fin 3 → ℝ) (hw : admissible w) :
    (∑ e, quotient w (witness e))/3 = 2 := by
  simp only [witness_value w hw,Fin.sum_univ_three]
  linarith [linear_weights hw]

private theorem large_weight (w : Fin 3 → ℝ) (hw : admissible w) :
    ∃ e : Fin 3, (1/3:ℝ) ≤ w e := by
  by_contra! h
  linarith [linear_weights hw,h 0,h 1,h 2]

private theorem maximin_value : IsGreatest lowerValues 2 := by
  refine ⟨⟨uniform,uniform_value.1,fun f hf => (uniform_value.2 f hf).ge⟩,?_⟩
  intro t ht
  obtain ⟨w, hw, hall⟩ := ht
  obtain ⟨e, he⟩ := large_weight w hw
  have h := hall (witness e) (witnesses_centered e)
  rw [witness_value w hw e] at h
  linarith

private theorem range_witness (f : Fin 3 → ℝ) (hf : centered f) :
    ∃ e : Fin 3, 3*squaredMass f ≤ 2*(difference f e)^2 := by
  have ordered (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
      (a-b)^2+(a-c)^2+(b-c)^2 ≤ 2*(a-c)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hbc)]
  by_contra! h
  have ht := total_differences f hf
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  norm_num [difference] at h0 h1 h2
  rcases le_total (f 0) (f 1) with h01 | h10
  · rcases le_total (f 1) (f 2) with h12 | h21
    · nlinarith only [ht,h1,ordered _ _ _ h01 h12]
    · rcases le_total (f 0) (f 2) with h02 | h20
      · nlinarith only [ht,h0,ordered _ _ _ h02 h21]
      · nlinarith only [ht,h2,ordered _ _ _ h20 h01]
  · rcases le_total (f 0) (f 2) with h02 | h20
    · nlinarith only [ht,h2,ordered _ _ _ h10 h02]
    · rcases le_total (f 1) (f 2) with h12 | h21
      · nlinarith only [ht,h0,ordered _ _ _ h12 h20]
      · nlinarith only [ht,h1,ordered _ _ _ h21 h10]

private def pointWeight (e i : Fin 3) : ℝ := if i=e then 1 else 0

private theorem point_admissible (e : Fin 3) : admissible (pointWeight e) := by
  constructor
  · intro i
    unfold pointWeight
    split <;> norm_num
  · simp [pointWeight]

private theorem point_quotient (f : Fin 3 → ℝ) (e : Fin 3) :
    quotient (pointWeight e) f = 2*(difference f e)^2/squaredMass f := by
  rw [quotient_formula]
  rcases cases_three e with h | h | h <;> subst e <;> norm_num [pointWeight,difference,Fin.ext_iff]

private theorem minimax_value : IsLeast upperValues 3 := by
  refine ⟨⟨witness 0,witnesses_centered 0,fun w hw => ?_⟩,?_⟩
  · rw [witness_value w hw]
    linarith [hw.1 0]
  · intro t ht
    obtain ⟨f,hf,hall⟩ := ht
    obtain ⟨e,he⟩ := range_witness f hf
    have hk : 3 ≤ quotient (pointWeight e) f := by
      rw [point_quotient, le_div_iff₀ (mass_pos f hf)]
      exact he
    exact hk.trans (hall _ (point_admissible e))

private theorem no_pure_saddle :
    ¬ (∃ w f, admissible w ∧ centered f ∧
      (∀ v, admissible v → quotient v f ≤ quotient w f) ∧
      (∀ g, centered g → quotient w f ≤ quotient w g)) := by
  rintro ⟨w,f,hw,hf,hup,hlo⟩
  have h₁ : quotient w f ≤ 2 := maximin_value.2 ⟨w,hw,hlo⟩
  have h₂ : 3 ≤ quotient w f := minimax_value.2 ⟨f,hf,hup⟩
  linarith

private theorem quadratic_form (I : Type) [Fintype I] (μ : I → ℝ)
    (J : I → I → ℝ) (t : ℝ) (hμ : (∑ i, μ i) = 1) :
    ((∀ f, average μ f = 0 → t*weightedSquare μ f ≤ dirichlet J f) ↔
      (∀ f, t*(weightedSquare μ f-(average μ f)^2) ≤ dirichlet J f)) := by
  constructor
  · intro h f
    let m := average μ f
    let g : I → ℝ := fun i => f i-m
    have hg : average μ g = 0 := by
      unfold average
      simp only [g, mul_sub, sum_sub_distrib, ← sum_mul, hμ, one_mul]
      exact sub_self m
    have hsq : weightedSquare μ g = weightedSquare μ f - m^2 := by
      have hterm (i : I) : μ i*(g i)^2 = μ i*(f i)^2-(2*m)*(μ i*f i) + m^2*μ i := by
        dsimp [g]
        ring
      unfold weightedSquare
      simp only [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ, mul_one]
      change weightedSquare μ f - (2*m)*m + m^2 = weightedSquare μ f - m^2
      ring
    have he : dirichlet J g = dirichlet J f := by
      unfold dirichlet
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      dsimp [g]
      ring
    simpa only [hsq, he] using h g hg
  · intro h f hf
    simpa [hf] using h f

end DirichletMinimax

theorem OMA.solution : type_of% @OMA.S_mo_347894.main :=
  ⟨DirichletMinimax.original_degeneracy,DirichletMinimax.kernel_properties,
    DirichletMinimax.maximin_value,DirichletMinimax.minimax_value,DirichletMinimax.uniform_value,
    ⟨DirichletMinimax.witnesses_centered,DirichletMinimax.mixed_value⟩,DirichletMinimax.no_pure_saddle,
    DirichletMinimax.quadratic_form⟩
