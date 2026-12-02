import OMAStatements.S_mo_412756

namespace OMA.P_mo_412756

open OMA.S_mo_412756 MeasureTheory Filter Set Finset
open scoped Topology

variable {m : ℕ} {f w : Tangent m → ℝ}

private lemma cd_dir (h : ContDiff ℝ 2 f) (i : Fin m) : ContDiff ℝ 1 (dir i f) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma ct_dir (h : ContDiff ℝ 1 f) (i : Fin m) : Continuous (dir i f) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma cs_dir (h : HasCompactSupport f) (i : Fin m) : HasCompactSupport (dir i f) :=
  h.fderiv_apply ..

private lemma ct_lap (h : ContDiff ℝ 2 f) : Continuous (tangLap f) :=
  continuous_finsetSum _ fun i _ => ct_dir (cd_dir h i) i

private lemma cs_lap (h : HasCompactSupport f) : HasCompactSupport (tangLap f) := by
  change HasCompactSupport (fun x => ∑ i, dir i (dir i f) x)
  simp_rw [← Finset.sum_apply]
  exact
    (HasCompactSupport.finset_sum (s := Finset.univ) fun i _ => cs_dir (cs_dir h i) i)

private lemma cci {g : Tangent m → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hc : HasCompactSupport g) : Integrable (fun x => f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left

private lemma ibp (hf : ContDiff ℝ 1 f) (hw : ContDiff ℝ 1 w) (hc : HasCompactSupport w) (i : Fin m) :
    (∫ x, f x * dir i w x) = -(∫ x, dir i f x * w x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (cci (ct_dir hf i) hw.continuous hc) (cci hf.continuous (ct_dir hw i) (cs_dir hc i))
    (cci hf.continuous hw.continuous hc)
    (fun x _ => hf.differentiable one_ne_zero x) (fun x _ => hw.differentiable one_ne_zero x)

private lemma green (hf : ContDiff ℝ 2 f) (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
    (∫ x, tangLap f x * w x) = ∫ x, f x * tangLap w x := by
  have hi (i : Fin m) : (∫ x, dir i (dir i f) x * w x) = ∫ x, f x * dir i (dir i w) x := by
    have h₁ := ibp (cd_dir hf i) (hw.of_le (by norm_num)) hc i
    have h₂ := ibp (hf.of_le (by norm_num)) (cd_dir hw i) (cs_dir hc i) i
    linarith
  simp_rw [tangLap, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => cci (ct_dir (cd_dir hf i) i) hw.continuous hc),
    integral_finsetSum _ (fun i _ => cci hf.continuous (ct_dir (cd_dir hw i) i) (cs_dir (cs_dir hc i) i))]
  exact Finset.sum_congr rfl fun i _ => hi i

private lemma test_bound (hf : Continuous f) (hw : Continuous w) (hc : HasCompactSupport w)
    {ε : ℝ} (h : ∀ x, |f x| ≤ ε) : |∫ x, f x*w x| ≤ ε*(∫ x, |w x|) := by
  calc |∫ x, f x*w x| ≤ ∫ x, |f x*w x| := abs_integral_le_integral_abs
       _ ≤ ∫ x, ε*|w x| := by
         apply integral_mono (cci hf hw hc).abs ((hw.abs.integrable_of_hasCompactSupport hc.abs).const_mul _)
         intro x
         change |f x * w x| ≤ ε * |w x|
         rw [abs_mul]
         exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)
       _ = _ := integral_const_mul ..

private lemma lap_germ_zero {x : Tangent m} (h : f =ᶠ[𝓝 x] 0) : tangLap f x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have he : dir i f =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    simp [dir,hy.fderiv_eq]
  simp [dir,he.fderiv_eq]

private lemma gen_germ_zero {F : Full m → ℝ} {z : Full m} (h : F =ᶠ[𝓝 z] 0) :
    generator F z = 0 := by
  have ht : (fun x => F (x,z.2)) =ᶠ[𝓝 z.1] 0 :=
    h.comp_tendsto ((continuous_id.prodMk continuous_const).tendsto z.1)
  have hn : (fun t => F (z.1,t)) =ᶠ[𝓝 z.2] 0 :=
    h.comp_tendsto ((continuous_const.prodMk continuous_id).tendsto z.2)
  have h₂ := hn.deriv.deriv_eq
  simp [generator,lap_germ_zero ht,h₂]

private lemma test_function {w : Tangent m → ℝ} (hw : ContDiff ℝ 2 w) (hc : HasCompactSupport w) :
    ∃ F : Full m → ℝ, Neumann F ∧ (∀ x, F (x,0)=0) ∧ (∀ x, generator F (x,0) = w x) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  let F (z : Full m) := w z.1 * (z.2^2 * b z.2)
  let S := tsupport w ×ˢ tsupport (b : ℝ → ℝ)
  have hS : IsCompact S := hc.prod b.hasCompactSupport
  have hzero {z : Full m} (hz : z ∉ S) : F z = 0 := by
    by_cases hx : z.1 ∈ tsupport w
    · have ht : z.2 ∉ tsupport (b : ℝ → ℝ) := fun ht => hz ⟨hx,ht⟩
      simp [F,image_eq_zero_of_notMem_tsupport ht]
    · simp [F,image_eq_zero_of_notMem_tsupport hx]
  have hnear (x : Tangent m) : (fun t => F (x,t)) =ᶠ[𝓝 0] (fun t => w x * t^2) := by
    filter_upwards [b.eventuallyEq_one] with t ht
    simp [F,show b t = 1 from ht]
  have hfirst (x : Tangent m) : deriv (fun t : ℝ => w x*t^2) = (fun t => w x*(2*t)) := by
    ext t
    simp
  have htrace : ∀ x, F (x,0) = 0 := by simp [F]
  refine ⟨F, ⟨?_, ?_, ?_, ?_⟩, htrace, ?_⟩
  · exact (hw.comp contDiff_fst).mul ((contDiff_snd.pow 2).mul (b.contDiff.comp contDiff_snd))
  · intro ε hε
    exact ⟨S,hS,fun z hz _ => by rw [hzero hz,abs_zero]; exact hε.le⟩
  · intro ε hε
    refine ⟨S,hS,fun z hz _ => ?_⟩
    have hn : F =ᶠ[𝓝 z] 0 := by
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hz] with y hy
      exact hzero hy
    rw [gen_germ_zero hn, abs_zero]
    exact hε.le
  · intro x
    rw [(hnear x).deriv_eq, hfirst]
    simp
  · intro x
    have ht : (fun x => F (x,0)) = (0 : Tangent m → ℝ) := funext htrace
    rw [generator,ht,lap_germ_zero (Filter.EventuallyEq.refl _ _), (hnear x).deriv.deriv_eq, hfirst]
    simp [deriv_const_mul_field']

private lemma not_core (m : ℕ) : ¬ CoreInDimension m := by
  intro h
  let b : ContDiffBump (0 : Tangent m) := ⟨1,2,by norm_num,by norm_num⟩
  let w : Tangent m → ℝ := b
  have hw : ContDiff ℝ 2 w := b.contDiff
  have hc : HasCompactSupport w := b.hasCompactSupport
  obtain ⟨F,hF,htrace,hgen⟩ := test_function hw hc
  let I := ∫ x, w x * w x
  have hw0 : w 0 = 1 := b.eventuallyEq_one.eq_of_nhds
  have hI : 0 < I := (hw.continuous.mul hw.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc.mul_right (fun x => mul_self_nonneg _) (x := 0) (by simpa only [hw0,one_mul] using one_ne_zero)
  let C := (∫ x, |w x|) + (∫ x, |tangLap w x|)/2
  have hle (ε : ℝ) (hε : 0 < ε) : I ≤ ε*C := by
    obtain ⟨G,hG,hsecond,happrox⟩ := h F hF ε hε
    let g (x : Tangent m) := G (x,0)
    have hg : ContDiff ℝ 2 g := hG.1.comp (contDiff_id.prodMk contDiff_const)
    have heval (x) : generator G (x,0) = tangLap g x/2 := by simp [generator,hsecond,g]
    have hsmall (x) : |g x| ≤ ε := by
      simpa [htrace,g] using (happrox (x,0) le_rfl).1.le
    have hs (x) : |w x - tangLap g x / 2| ≤ ε := by
      simpa only [hgen,heval] using (happrox (x,0) le_rfl).2.le
    have e₁ := test_bound (f := fun x => w x - tangLap g x/2) (hw.continuous.sub ((ct_lap hg).div_const 2)) hw.continuous hc hs
    have e₂ := test_bound hg.continuous (ct_lap hw) (cs_lap hc) hsmall
    have he : I = (∫ x, (w x-tangLap g x/2)*w x) + (∫ x, g x*tangLap w x)/2 := by
      rw [← green hg hw hc, ← integral_div, ← integral_add
        (cci (f := fun x => w x - tangLap g x/2) (hw.continuous.sub ((ct_lap hg).div_const 2)) hw.continuous hc)
        ((cci (ct_lap hg) hw.continuous hc).div_const 2)]
      apply integral_congr_ae
      filter_upwards with x
      ring
    rw [he]
    dsimp only [C]
    have ha := (le_abs_self _).trans e₁
    have hb := (le_abs_self _).trans e₂
    linarith
  have ht : Tendsto (fun j : ℕ => (1/((j:ℝ)+1))*C) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const C
  exact hI.not_ge (ge_of_tendsto' ht (fun j => hle _ (by positivity)))

end OMA.P_mo_412756

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412756.main) := by
  intro h
  exact OMA.P_mo_412756.not_core 1 (h 1)

