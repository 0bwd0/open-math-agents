import OMAStatements.S_mo_383561

namespace OMA.X_mo_383561

open OMA.S_mo_383561 MeasureTheory Set Filter
open scoped Topology FourierTransform

def g (x : E 3) : ℝ := 2+x 2-x 0*x 1
def dg (x v : E 3) : ℝ := v 2 - v 0*x 1 - x 0*v 1
def chart (x : E 3) : E 3 × ℝ := (x,(g x)^2)
def normal (x : E 3) : E 3 × ℝ := (![2*g x*x 1,2*g x*x 0,-2*g x],1)

lemma step (x v : E 3) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => (x+t • v) i) (v i) 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)

lemma grad (x v : E 3) :
    HasDerivAt (fun t : ℝ => g (x+t • v)) (dg x v) 0 := by
  simpa only [g,dg,Pi.sub_def,Pi.mul_def,zero_smul,add_zero,sub_add_eq_sub_sub] using
    (((step x v 2).const_add 2).sub ((step x v 0).mul (step x v 1)))

lemma grad_dg (x v w : E 3) :
    HasDerivAt (fun t : ℝ => dg (x+t • w) v) (-v 0*w 1-w 0*v 1) 0 := by
  simpa [dg,Pi.sub_def] using (((hasDerivAt_const (0:ℝ) (v 2)).sub ((step x w 1).const_mul (v 0))).sub
    ((step x w 0).mul_const (v 1)))

lemma grad_dot (a x v : E 3) :
    HasDerivAt (fun t : ℝ => dot a (x+t • v)) (dot a v) 0 := by
  unfold dot
  exact HasDerivAt.fun_sum (fun i _ => (step x v i).const_mul (a i))

lemma chart_deriv (x v : E 3) : direction chart x v = (v,2*g x*dg x v) := by
  apply HasDerivAt.deriv
  apply HasDerivAt.prodMk
  · simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  · simpa using (grad x v).fun_pow 2

lemma phase_deriv (n : E 3 × ℝ) (x v : E 3) :
    direction (fun y => pair n (chart y)) x v = dot n.1 v + n.2*(2*g x*dg x v) := by
  apply HasDerivAt.deriv
  simpa [pair,chart,Pi.add_def] using (grad_dot n.1 x v).add (((grad x v).fun_pow 2).const_mul n.2)

lemma phase_second (n : E 3 × ℝ) (x v w : E 3) :
    direction (fun y => direction (fun z => pair n (chart z)) y v) x w =
    n.2*(2*dg x w*dg x v + 2*g x*(-v 0*w 1-w 0*v 1)) := by
  simp_rw [phase_deriv]
  apply HasDerivAt.deriv
  convert (((((grad x w).const_mul 2).mul (grad_dg x v w)).const_mul n.2).const_add (dot n.1 v)) using 1 <;> simp

lemma curvature (x : E 3) (hx : ∀ i, x i ∈ Icc 0 1) : curved chart x := by
  have hg : 0 < g x := by
    have hh := mul_le_mul (hx 0).2 (hx 1).2 (hx 1).1 (by norm_num : (0:ℝ) ≤ 1)
    dsimp [g]
    linarith [(hx 2).1]
  refine ⟨fun a b h => ?_,normal x,?_,?_,?_⟩
  · simpa only [chart_deriv] using congrArg Prod.fst h
  · intro h
    exact one_ne_zero (show (1:ℝ)=0 from congrArg Prod.snd h)
  · intro v
    rw [phase_deriv]
    simp [normal,dot,Fin.sum_univ_three,dg]
    ring
  · intro v h
    simp_rw [phase_second] at h
    have h2 := h ![0,0,1]
    have h1 := h ![0,1,0]
    have h0 := h ![1,0,0]
    simp [normal,dg] at h0 h1 h2
    rw [h2] at h0 h1
    have hv0 : v 0 = 0 := by apply (mul_eq_zero.mp (show g x * v 0 = 0 by nlinarith [h2,h1])).resolve_left hg.ne'
    have hv1 : v 1 = 0 := by apply (mul_eq_zero.mp (show g x * v 1 = 0 by nlinarith [h2,h0])).resolve_left hg.ne'
    funext i
    fin_cases i <;> simp_all

noncomputable def bump : ContDiffBump (3/8 : ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩
noncomputable def dens := bump.normed volume
noncomputable def law : Measure ℝ := volume.withDensity (fun y => ENNReal.ofReal (dens y))

lemma density_pos (x : ℝ) : 0 ≤ dens x := bump.nonneg_normed x
lemma density_cont : Continuous dens := bump.continuous_normed
lemma density_supp : HasCompactSupport dens := bump.hasCompactSupport_normed
lemma law_prob : IsProbabilityMeasure law := ⟨by
  rw [law,dens,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal bump.integrable_normed (.of_forall density_pos),
    bump.integral_normed,ENNReal.ofReal_one]⟩

lemma in_interval : ∀ᵐ x ∂law, x ∈ Icc (1/4:ℝ) (1/2) := by
  apply (ae_withDensity_iff (ENNReal.measurable_ofReal.comp density_cont.measurable)).2
  refine .of_forall fun x hx => ?_
  have hmem : x ∈ Function.support (bump.normed volume) := fun he => hx (by simp [dens,he])
  rw [bump.support_normed_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at hmem
  change -((1:ℝ)/8) < x-3/8 ∧ x-3/8 < 1/8 at hmem
  exact ⟨by linarith [hmem.1],by linarith [hmem.2]⟩

lemma change_law {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :
    (∫ x, f x ∂law) = ∫ x, dens x • f x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul]
  · simp [ENNReal.toReal_ofReal,density_pos]
  · exact ENNReal.measurable_ofReal.comp density_cont.measurable
  · exact .of_forall fun x => ENNReal.ofReal_lt_top

noncomputable def signal : SchwartzMap ℝ ℂ :=
  (density_supp.comp_left (show Complex.ofReal (0:ℝ) = 0 from rfl)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff_normed)

noncomputable def phi : SchwartzMap ℝ ℂ := 𝓕 signal

lemma phi_char (a : ℝ) : (∫ x, osc (a*x) ∂law) = phi a := by
  rw [change_law,phi,SchwartzMap.fourier_coe,Real.fourier_eq]
  apply integral_congr_ae
  refine .of_forall fun x => ?_
  change dens x • osc (a*x) = (Real.fourierChar (-inner ℝ x a)) • (dens x : ℂ)
  simp [osc,Circle.smul_def,Complex.real_smul,Real.inner_apply,mul_comm]

lemma norm_osc (t : ℝ) : ‖osc t‖ = 1 := Circle.norm_coe _
lemma osc_add (t s : ℝ) : osc (t+s) = osc t*osc s := by simp [osc,AddChar.map_add_eq_mul,mul_comm]

lemma int_phase {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) : Integrable (fun x => osc (f x)) μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' ?_ (.of_forall fun x => (norm_osc _).le)
  exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_neg)).measurable.comp hf |>.aestronglyMeasurable

noncomputable def trans (a b c : ℝ) : ℂ :=
  ∫ p : ℝ × ℝ, osc (a*p.1+b*p.2+c*p.1*p.2) ∂law.prod law

lemma trans_symm (a b c : ℝ) : trans a b c = trans b a c := by
  haveI := law_prob
  unfold trans
  rw [← integral_prod_swap (fun p : ℝ × ℝ => osc (b*p.1+a*p.2+c*p.1*p.2))]
  exact integral_congr_ae (.of_forall fun p => congrArg osc (by dsimp; ring))

lemma expand (a b c : ℝ) : trans a b c = ∫ y, osc (b*y)*phi (a+c*y) ∂law := by
  haveI := law_prob
  unfold trans
  rw [integral_prod_symm _ (int_phase _ _ (by fun_prop))]
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change (∫ x, osc (a*x+b*y+c*x*y) ∂law) = osc (b*y)*phi (a+c*y)
  rw [← phi_char,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp
    rw [← osc_add]
    congr 1
    ring)

lemma trans_bound (a b c : ℝ) : ‖trans a b c‖ ≤ ∫ y, ‖phi (a+c*y)‖ ∂law := by
  rw [expand]
  simpa only [norm_mul,norm_osc,one_mul] using
    norm_integral_le_integral_norm (μ := law) (fun y => osc (b*y)*phi (a+c*y))

noncomputable def H : ℝ := SchwartzMap.seminorm ℝ 1 0 phi
noncomputable def B : ℝ := 1/(∫ x : ℝ, bump x)
noncomputable def J : ℝ := ∫ x : ℝ, ‖phi x‖

lemma phi_decay (t : ℝ) : |t| * ‖phi t‖ ≤ H := by
  simpa [H,Real.norm_eq_abs] using phi.norm_pow_mul_le_seminorm ℝ 1 t

lemma linear_large (a b c : ℝ) (ha : |c| ≤ |a|) : |a| * ‖trans a b c‖ ≤ 2*H := by
  haveI := law_prob
  calc
    _ ≤ |a| * ∫ y, ‖phi (a+c*y)‖ ∂law := mul_le_mul_of_nonneg_left (trans_bound ..) (abs_nonneg _)
    _ = ∫ y, |a| * ‖phi (a+c*y)‖ ∂law := (integral_const_mul _ _).symm
    _ ≤ ∫ _y : ℝ, 2*H ∂law := by
      apply integral_mono_of_nonneg (by filter_upwards with y; positivity) (integrable_const _)
      filter_upwards [in_interval] with y hy
      have hy' : |y| ≤ 1/2 := by rw [abs_of_nonneg (by linarith [hy.1] : 0 ≤ y)]; exact hy.2
      have hc : |c*y| ≤ |a| * (1/2) := by
        rw [abs_mul]
        exact mul_le_mul ha hy' (abs_nonneg _) (abs_nonneg _)
      have hab : |a| ≤ |a+c*y|+|c*y| := by simpa using abs_sub (a+c*y) (c*y)
      have ht : |a| ≤ 2*|a+c*y| := by linarith
      nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (phi (a+c*y))),phi_decay (a+c*y)]
    _ = _ := by simp

lemma dens_le (x : ℝ) : dens x ≤ B := by
  exact div_le_div_of_nonneg_right bump.le_one (integral_nonneg fun _ => bump.nonneg)

lemma mixed_large (a b c : ℝ) (hc : c ≠ 0) : |c| * ‖trans a b c‖ ≤ B*J := by
  haveI := law_prob
  let f : ℝ → ℝ := fun t => ‖phi (a+t)‖
  have hf : Integrable f := phi.integrable.norm.comp_add_left a
  have hc' : 0 < |c| := abs_pos.mpr hc
  have ht : (∫ y, ‖phi (a+c*y)‖) = |c|⁻¹ * J := by
    change (∫ y, f (c*y)) = _
    rw [Measure.integral_comp_mul_left,abs_inv,smul_eq_mul]
    congr 1
    exact integral_add_left_eq_self (fun t => ‖phi t‖) a
  have h : (∫ y, ‖phi (a+c*y)‖ ∂law) ≤ B*(|c|⁻¹*J) := by
    rw [change_law,← ht,← integral_const_mul]
    apply integral_mono_of_nonneg (by filter_upwards with y; exact mul_nonneg (density_pos y) (norm_nonneg _))
      ((hf.comp_mul_left' hc).const_mul B)
    exact .of_forall fun y => mul_le_mul_of_nonneg_right (dens_le y) (norm_nonneg _)
  calc
    _ ≤ |c| * (B*(|c|⁻¹*J)) := mul_le_mul_of_nonneg_left ((trans_bound ..).trans h) hc'.le
    _ = _ := by field_simp

def surf (p : ℝ × ℝ) : E 3 := ![p.1,p.2,p.1*p.2]

lemma surf_cont : Continuous surf := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [surf] <;> fun_prop

noncomputable def source : Measure (E 3) := (law.prod law).map surf

lemma source_prob : IsProbabilityMeasure source := by
  haveI := law_prob
  exact Measure.isProbabilityMeasure_map surf_cont.measurable.aemeasurable

lemma surf_dot (u : E 3) (p : ℝ × ℝ) : dot u (surf p) = u 0*p.1+u 1*p.2+u 2*p.1*p.2 := by
  simp [dot,surf,Fin.sum_univ_three]
  ring

lemma source_fourier (u : E 3) :
    (∫ x, osc (dot u x) ∂source) = trans (u 0) (u 1) (u 2) := by
  rw [source,integral_map surf_cont.measurable.aemeasurable]
  · simp only [surf_dot,trans]
  · apply Measurable.aestronglyMeasurable
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_neg)).measurable.comp
      (by unfold dot; fun_prop)

lemma norm_three (u : E 3) : ‖u‖ = max (max |u 0| |u 1|) |u 2| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans (le_max_right _ _))).mpr
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs]
  · exact max_le (max_le (norm_le_pi_norm u 0) (norm_le_pi_norm u 1)) (norm_le_pi_norm u 2)

lemma source_decay : decays (fun u => ∫ x, osc (dot u x) ∂source) 2 := by
  refine ⟨max (2*H) (B*J),?_⟩
  intro u hu
  change ‖u‖^(2/2:ℝ) * ‖∫ x, osc (dot u x) ∂source‖ ≤ _
  rw [source_fourier,norm_three]
  rw [norm_three] at hu
  norm_num only [div_self (by norm_num : (2:ℝ) ≠ 0),Real.rpow_one]
  by_cases h : max |u 0| |u 1| ≤ |u 2|
  · rw [max_eq_right h] at *
    have hc : u 2 ≠ 0 := by intro hh; norm_num [hh] at hu
    exact (mixed_large _ _ _ hc).trans (le_max_right _ _)
  · rw [max_eq_left (le_of_not_ge h)]
    rcases le_total |u 0| |u 1| with h'|h'
    · rw [max_eq_right h'] at *
      rw [trans_symm]
      exact (linear_large _ _ _ (le_of_not_ge h)).trans (le_max_left _ _)
    · rw [max_eq_left h'] at *
      exact (linear_large _ _ _ (le_of_not_ge h)).trans (le_max_left _ _)

lemma support_source : ∃ K : Set (E 3), IsCompact K ∧ K ⊆ {x | ∀ i, x i ∈ Ioo 0 1} ∧ ∀ᵐ x ∂source, x ∈ K := by
  haveI := law_prob
  let D := Icc (1/4:ℝ) (1/2)
  let K := surf '' (D ×ˢ D)
  have hk : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image surf_cont
  refine ⟨K,hk,?_,?_⟩
  · rintro _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ i
    change 1/4 ≤ a ∧ a ≤ 1/2 at ha
    change 1/4 ≤ b ∧ b ≤ 1/2 at hb
    have ha' : 0 < a := by linarith [ha.1]
    have hb' : 0 < b := by linarith [hb.1]
    fin_cases i <;> simp [surf,Set.mem_Ioo] <;>
      constructor <;> first | linarith [ha.1,ha.2,hb.1,hb.2] | positivity |
        nlinarith [mul_nonneg (by linarith [ha.2] : 0 ≤ 1-a) hb'.le,hb.2]
  · apply (ae_map_iff surf_cont.measurable.aemeasurable (show MeasurableSet {x | x ∈ K} from hk.measurableSet)).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae in_interval,Measure.quasiMeasurePreserving_snd.ae in_interval] with p h₁ h₂
    exact ⟨p,⟨h₁,h₂⟩,rfl⟩

lemma no_decay (t : ℝ) : ‖∫ x, osc (pair ((0:E 3),t) (chart x)) ∂source‖ = 1 := by
  haveI := law_prob
  have h (p : ℝ × ℝ) : pair ((0:E 3),t) (chart (surf p)) = t*4 := by
    simp [pair,chart,surf,dot,g] <;> norm_num
  rw [source,integral_map surf_cont.measurable.aemeasurable]
  · simp only [h,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,norm_osc]
  · apply Measurable.aestronglyMeasurable
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_neg)).measurable.comp
      (by unfold pair dot chart g; fun_prop)

end OMA.X_mo_383561

open OMA.X_mo_383561 OMA.S_mo_383561 Filter Set
open scoped Topology ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383561.main) := by
  intro hall
  haveI := source_prob
  have smooth : ContDiff ℝ ∞ chart := by unfold chart g; fun_prop
  obtain ⟨β,hβ,C,hC⟩ := hall 3 (by decide) source support_source chart
    (fun x hx => ⟨smooth.contDiffAt,curvature x hx⟩) 2 (by norm_num) source_decay
  have hlim := tendsto_rpow_atTop (by positivity : 0 < β/2)
  obtain ⟨t,ht,hbig⟩ := ((eventually_ge_atTop (1:ℝ)).and (hlim.eventually (eventually_gt_atTop C))).exists
  have hn : ‖((0:E 3),t)‖ = t := by simp [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ t),max_eq_right (by linarith : 0 ≤ t)]
  have hh := hC ((0:E 3),t) (hn.symm ▸ ht)
  rw [hn,no_decay,mul_one] at hh
  exact (not_lt_of_ge hh) hbig
