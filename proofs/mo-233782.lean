import OMAStatements.S_mo_233782

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA_mo_233782

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def R : ℝ := (3 / (4 * Real.pi)) ^ (1 / 3 : ℝ)

private lemma R_pos : 0 < R := by
  unfold R
  positivity

private lemma R_pow_three : R ^ 3 = 3 / (4 * Real.pi) := by
  unfold R
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private noncomputable def f (s : ℝ) : ℝ :=
  if s ≤ R ^ 2 then (2 * Real.pi / 3) * s - 2 * Real.pi * R ^ 2
  else -(4 * Real.pi / 3) * R ^ 3 * s ^ (-(1 / 2 : ℝ))

private noncomputable def f' (s : ℝ) : ℝ :=
  if s ≤ R ^ 2 then 2 * Real.pi / 3
  else (2 * Real.pi / 3) * R ^ 3 * s ^ (-(3 / 2 : ℝ))

private lemma f_eq_on_R2 :
    -(4 * Real.pi / 3) * R ^ 3 * (R ^ 2) ^ (-(1 / 2 : ℝ)) =
      (2 * Real.pi / 3) * R ^ 2 - 2 * Real.pi * R ^ 2 := by
  have hR : 0 < R := R_pos
  have hsqrt : (R ^ 2) ^ (-(1 / 2 : ℝ)) = R⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num [Real.rpow_neg_one]
  rw [hsqrt]
  field_simp [hR.ne']
  ring

private lemma f'_eq_on_R2 :
    (2 * Real.pi / 3) * R ^ 3 * (R ^ 2) ^ (-(3 / 2 : ℝ)) = 2 * Real.pi / 3 := by
  have hR : 0 < R := R_pos
  have hr : (R ^ 2) ^ (-(3 / 2 : ℝ)) = (R ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num [Real.rpow_neg hR.le, Real.rpow_natCast]
  rw [hr]
  field_simp [hR.ne']

private lemma hasDerivAt_f (s : ℝ) : HasDerivAt f (f' s) s := by
  have hR2 : 0 < R ^ 2 := sq_pos_of_pos R_pos
  have hg1 : ∀ x : ℝ, HasDerivAt (fun t => (2 * Real.pi / 3) * t - 2 * Real.pi * R ^ 2)
      (2 * Real.pi / 3) x := fun x => by
    simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi / 3)).sub_const (2 * Real.pi * R ^ 2)
  have hg2 : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t => -(4 * Real.pi / 3) * R ^ 3 * t ^ (-(1 / 2 : ℝ)))
        ((2 * Real.pi / 3) * R ^ 3 * x ^ (-(3 / 2 : ℝ))) x := fun x hx => by
    have hpow := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (x := x) (Or.inl hx.ne')
    have hm := hpow.const_mul (-(4 * Real.pi / 3) * R ^ 3)
    exact hm.congr_deriv (by rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring)
  rcases lt_trichotomy s (R ^ 2) with hs | rfl | hs
  · have hmem : Set.Iio (R ^ 2) ∈ 𝓝 s := isOpen_Iio.mem_nhds hs
    have heq : f =ᶠ[𝓝 s] fun t => (2 * Real.pi / 3) * t - 2 * Real.pi * R ^ 2 :=
      Filter.eventually_of_mem hmem fun t ht => if_pos (le_of_lt ht)
    rw [f', if_pos hs.le]
    exact (hg1 s).congr_of_eventuallyEq heq
  · have h1 : HasDerivWithinAt f (2 * Real.pi / 3) (Set.Iic (R ^ 2)) (R ^ 2) := by
      refine (hg1 (R ^ 2)).hasDerivWithinAt.congr (fun t ht => if_pos ht) (if_pos le_rfl)
    have h2 : HasDerivWithinAt f (2 * Real.pi / 3) (Set.Ici (R ^ 2)) (R ^ 2) := by
      rw [← f'_eq_on_R2]
      refine (hg2 (R ^ 2) hR2).hasDerivWithinAt.congr (fun t (ht : R ^ 2 ≤ t) => ?_) ?_
      · rcases eq_or_lt_of_le ht with rfl | hlt
        · rw [f, if_pos le_rfl, ← f_eq_on_R2]
        · rw [f, if_neg (not_le.mpr hlt)]
      · rw [f, if_pos le_rfl, ← f_eq_on_R2]
    have hu := h1.union h2
    rw [Set.Iic_union_Ici] at hu
    rw [hasDerivWithinAt_univ] at hu
    simpa [f', if_pos le_rfl] using hu
  · have hmem : Set.Ioi (R ^ 2) ∈ 𝓝 s := isOpen_Ioi.mem_nhds hs
    have heq : f =ᶠ[𝓝 s] fun t => -(4 * Real.pi / 3) * R ^ 3 * t ^ (-(1 / 2 : ℝ)) :=
      Filter.eventually_of_mem hmem fun t ht => if_neg (not_le.mpr ht)
    rw [f', if_neg (not_le.mpr hs)]
    exact (hg2 s (hR2.trans hs)).congr_of_eventuallyEq heq

private lemma contDiff_f : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s => (hasDerivAt_f s).differentiableAt, ?_⟩
  have hderiv_eq : deriv f = f' := funext fun s => (hasDerivAt_f s).deriv
  rw [hderiv_eq]
  have h1 : ContinuousOn f' (Set.Iic (R ^ 2)) :=
    continuousOn_const.congr fun s hs => by rw [f', if_pos (Set.mem_Iic.mp hs)]
  have h2 : ContinuousOn f' (Set.Ici (R ^ 2)) := by
    have h2_aux : ContinuousOn (fun s : ℝ => (2 * Real.pi / 3) * R ^ 3 * s ^ (-(3 / 2 : ℝ)))
        (Set.Ici (R ^ 2)) := by
      refine ContinuousOn.mul continuousOn_const ?_
      exact ContinuousOn.rpow_const continuousOn_id fun x hx =>
        Or.inl ((sq_pos_of_pos R_pos).trans_le hx).ne'
    refine h2_aux.congr fun s (hs : R ^ 2 ≤ s) => ?_
    rcases eq_or_lt_of_le hs with rfl | hlt
    · dsimp only
      rw [f', if_pos le_rfl, f'_eq_on_R2]
    · rw [f', if_neg (not_le.mpr hlt)]
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := R ^ 2)]
  exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

private noncomputable def nrmSq (x : E3) : ℝ := ∑ i : Fin 3, (x i) ^ 2

private lemma nrmSq_eq_norm_sq (x : E3) : nrmSq x = ‖x‖ ^ 2 := by
  simp only [nrmSq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

private lemma contDiff_nrmSq : ContDiff ℝ 1 nrmSq := by
  have heq : nrmSq = fun x : E3 => inner ℝ x x := by
    ext x
    rw [nrmSq_eq_norm_sq, real_inner_self_eq_norm_sq]
  rw [heq]
  exact ContDiff.inner ℝ contDiff_id contDiff_id

private lemma nrmSq_add_single (x : E3) (i : Fin 3) (t : ℝ) :
    nrmSq (x + t • EuclideanSpace.single i (1 : ℝ)) = nrmSq x + 2 * x i * t + t ^ 2 := by
  simp only [nrmSq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

private noncomputable def φ (x : E3) : ℝ := f (nrmSq x)

end OMA_mo_233782

theorem OMA.solution : type_of% @OMA.S_mo_233782.main := by
  intro hall
  let D : Set OMA_mo_233782.E3 := Metric.ball 0 OMA_mo_233782.R
  have hOpen : IsOpen D := Metric.isOpen_ball
  have hSC : SimplyConnectedSpace D := by
    refine IsSimplyConnected.simplyConnectedSpace ?_
    rw [isSimplyConnected_iff_exists_homotopy_refl_forall_mem]
    refine ⟨(convex_ball (0 : OMA_mo_233782.E3) OMA_mo_233782.R).isPathConnected
      (Metric.nonempty_ball.mpr OMA_mo_233782.R_pos), fun x p hp => ?_⟩
    have hx : x ∈ D := by simpa using hp 0
    refine ⟨{
      toFun := fun (t, s) => (1 - (t : ℝ)) • p s + (t : ℝ) • x
      continuous_toFun := by fun_prop
      map_zero_left := fun s => by simp
      map_one_left := fun s => by simp
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · simp [p.source, sub_smul]
        · simp [p.target, sub_smul]
    }, fun (t, s) => ?_⟩
    exact (convex_ball (0 : OMA_mo_233782.E3) OMA_mo_233782.R)
      (hp s) hx (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel (1 : ℝ) t)
  have hClos : closure D = Metric.closedBall 0 OMA_mo_233782.R :=
    closure_ball 0 OMA_mo_233782.R_pos.ne'
  have hVol : volume (closure D) = 1 := by
    rw [hClos, EuclideanSpace.volume_closedBall_fin_three,
      ← ENNReal.ofReal_pow OMA_mo_233782.R_pos.le 3,
      ← ENNReal.ofReal_mul (pow_nonneg OMA_mo_233782.R_pos.le 3),
      OMA_mo_233782.R_pow_three]
    have h1 : 3 / (4 * Real.pi) * (Real.pi * 4 / 3) = 1 := by
      field_simp [Real.pi_pos.ne']
    rw [h1, ENNReal.ofReal_one]
  have hCD : ContDiff ℝ 1 OMA_mo_233782.φ :=
    OMA_mo_233782.contDiff_f.comp OMA_mo_233782.contDiff_nrmSq
  have hTend : Tendsto OMA_mo_233782.φ (cocompact _) (𝓝 0) := by
    have hnorm : Tendsto (fun x : OMA_mo_233782.E3 => ‖x‖) (cocompact _) atTop :=
      tendsto_norm_cocompact_atTop
    have hbig : ∀ᶠ x in cocompact OMA_mo_233782.E3, OMA_mo_233782.R < ‖x‖ :=
      hnorm.eventually (eventually_gt_atTop OMA_mo_233782.R)
    have hlim : Tendsto (fun x : OMA_mo_233782.E3 =>
        -(4 * Real.pi / 3) * OMA_mo_233782.R ^ 3 * ‖x‖⁻¹) (cocompact _) (𝓝 0) := by
      have h0 := (tendsto_inv_atTop_zero.comp hnorm).const_mul
        (-(4 * Real.pi / 3) * OMA_mo_233782.R ^ 3)
      rw [mul_zero] at h0
      exact h0.congr fun x => by simp only [Function.comp_apply]
    refine hlim.congr' (hbig.mono fun x hx => ?_)
    have hns : OMA_mo_233782.R ^ 2 < OMA_mo_233782.nrmSq x := by
      rw [OMA_mo_233782.nrmSq_eq_norm_sq]
      exact sq_lt_sq' (by linarith [OMA_mo_233782.R_pos]) hx
    have hnx : 0 < ‖x‖ := OMA_mo_233782.R_pos.trans hx
    simp only [OMA_mo_233782.φ, OMA_mo_233782.f, OMA_mo_233782.nrmSq_eq_norm_sq]
    rw [if_neg (not_le.mpr (by simpa [OMA_mo_233782.nrmSq_eq_norm_sq] using hns))]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnx.le]
    norm_num [Real.rpow_neg_one]
  have hLapOut : ∀ x, x ∉ closure D → OMA.S_mo_233782.hasLaplacianAt OMA_mo_233782.φ x 0 := by
    intro x hx
    rw [hClos, Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hns : OMA_mo_233782.R ^ 2 < OMA_mo_233782.nrmSq x := by
      rw [OMA_mo_233782.nrmSq_eq_norm_sq]
      exact sq_lt_sq' (by linarith [OMA_mo_233782.R_pos]) hx
    have hns_pos : 0 < OMA_mo_233782.nrmSq x :=
      (sq_pos_of_pos OMA_mo_233782.R_pos).trans hns
    let c := (4 * Real.pi / 3) * OMA_mo_233782.R ^ 3
    refine ⟨fun i => c * (OMA_mo_233782.nrmSq x ^ (-(3 / 2 : ℝ)) -
        3 * (x i) ^ 2 * OMA_mo_233782.nrmSq x ^ (-(5 / 2 : ℝ))), fun i => ?_, ?_⟩
    · let u : ℝ → ℝ := fun t => OMA_mo_233782.nrmSq x + 2 * x i * t + t ^ 2
      have hu_eq : ∀ t, OMA_mo_233782.nrmSq (x + t • EuclideanSpace.single i (1 : ℝ)) = u t :=
        OMA_mo_233782.nrmSq_add_single x i
      have hu_cont : Continuous u := by fun_prop
      have hu_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), OMA_mo_233782.R ^ 2 < u t :=
        hu_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa [u] using hns))
      have hderiv_u : ∀ t, HasDerivAt u (2 * x i + 2 * t) t := fun t => by
        have h1 : HasDerivAt (fun s : ℝ => OMA_mo_233782.nrmSq x + 2 * x i * s) (2 * x i) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * x i)).const_add (OMA_mo_233782.nrmSq x)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        simpa [u, Pi.add_def] using h1.add h2
      have hderiv_near : ∀ᶠ t in 𝓝 (0 : ℝ),
          deriv (fun s => OMA_mo_233782.φ (x + s • EuclideanSpace.single i (1 : ℝ))) t =
            c * (x i + t) * (u t) ^ (-(3 / 2 : ℝ)) := by
        refine hu_nhds.mono fun t ht => ?_
        have hmem : {s | OMA_mo_233782.R ^ 2 < u s} ∈ 𝓝 t :=
          (isOpen_Ioi.preimage hu_cont).mem_nhds ht
        have heq : (fun s => OMA_mo_233782.φ (x + s • EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 t]
            fun s => -c * (u s) ^ (-(1 / 2 : ℝ)) :=
          Filter.eventually_of_mem hmem fun s (hs : OMA_mo_233782.R ^ 2 < u s) => by
            simp only [OMA_mo_233782.φ, hu_eq s, OMA_mo_233782.f]
            rw [if_neg (not_le.mpr hs)]
            ring
        have hut_pos : 0 < u t := (sq_pos_of_pos OMA_mo_233782.R_pos).trans ht
        have hpow := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hut_pos.ne')).comp
          t (hderiv_u t)
        have hd := (hpow.const_mul (-c)).congr_of_eventuallyEq heq
        convert hd.deriv using 1
        norm_num
        ring
      have hlin : HasDerivAt (fun t => c * (x i + t)) c 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x i)).const_mul c)
      have hpow2 : HasDerivAt (fun t => (u t) ^ (-(3 / 2 : ℝ)))
          (-(3 / 2 : ℝ) * (OMA_mo_233782.nrmSq x) ^ (-(5 / 2 : ℝ)) * (2 * x i)) 0 := by
        have hu0 : u 0 = OMA_mo_233782.nrmSq x := by simp [u]
        have h0 := (Real.hasDerivAt_rpow_const (p := -(3 / 2 : ℝ)) (x := u 0)
          (Or.inl (by rw [hu0]; exact hns_pos.ne'))).comp 0 (hderiv_u 0)
        exact h0.congr_deriv (by rw [hu0]; norm_num)
      have hprod := hlin.mul hpow2
      refine hprod.congr_of_eventuallyEq hderiv_near |>.congr_deriv ?_
      simp [u]
      ring
    · have hsum : (∑ i : Fin 3, 3 * (x i) ^ 2) = 3 * OMA_mo_233782.nrmSq x := by
        rw [← Finset.mul_sum]
        rfl
      have hpow_eq : OMA_mo_233782.nrmSq x * OMA_mo_233782.nrmSq x ^ (-(5 / 2 : ℝ)) =
          OMA_mo_233782.nrmSq x ^ (-(3 / 2 : ℝ)) := by
        conv_lhs => lhs; rw [← Real.rpow_one (OMA_mo_233782.nrmSq x)]
        rw [← Real.rpow_add hns_pos]
        norm_num
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, ← Finset.sum_mul, hsum, mul_assoc 3, hpow_eq]
      ring
  have hLapIn : ∀ x ∈ D, OMA.S_mo_233782.hasLaplacianAt OMA_mo_233782.φ x (4 * Real.pi) := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hns : OMA_mo_233782.nrmSq x < OMA_mo_233782.R ^ 2 := by
      rw [OMA_mo_233782.nrmSq_eq_norm_sq]
      exact sq_lt_sq' (by linarith [norm_nonneg x, OMA_mo_233782.R_pos]) hx
    refine ⟨fun _ => 4 * Real.pi / 3, fun i => ?_, by simp; ring⟩
    let u : ℝ → ℝ := fun t => OMA_mo_233782.nrmSq x + 2 * x i * t + t ^ 2
    have hu_eq : ∀ t, OMA_mo_233782.nrmSq (x + t • EuclideanSpace.single i (1 : ℝ)) = u t :=
      OMA_mo_233782.nrmSq_add_single x i
    have hu_cont : Continuous u := by fun_prop
    have hu_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), u t < OMA_mo_233782.R ^ 2 :=
      hu_cont.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa [u] using hns))
    have hderiv_near : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv (fun s => OMA_mo_233782.φ (x + s • EuclideanSpace.single i (1 : ℝ))) t =
          (2 * Real.pi / 3) * (2 * x i + 2 * t) := by
      refine hu_nhds.mono fun t ht => ?_
      have hmem : {s | u s < OMA_mo_233782.R ^ 2} ∈ 𝓝 t :=
        (isOpen_Iio.preimage hu_cont).mem_nhds ht
      have heq : (fun s => OMA_mo_233782.φ (x + s • EuclideanSpace.single i (1 : ℝ))) =ᶠ[𝓝 t]
          fun s => (2 * Real.pi / 3) * u s - 2 * Real.pi * OMA_mo_233782.R ^ 2 :=
        Filter.eventually_of_mem hmem fun s (hs : u s < OMA_mo_233782.R ^ 2) => by
          simp only [OMA_mo_233782.φ, hu_eq s, OMA_mo_233782.f]
          rw [if_pos (le_of_lt hs)]
      have hdu : HasDerivAt u (2 * x i + 2 * t) t := by
        have h1 : HasDerivAt (fun s : ℝ => OMA_mo_233782.nrmSq x + 2 * x i * s) (2 * x i) t := by
          simpa using ((hasDerivAt_id t).const_mul (2 * x i)).const_add (OMA_mo_233782.nrmSq x)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        simpa [u, Pi.add_def] using h1.add h2
      exact (((hdu.const_mul (2 * Real.pi / 3)).sub_const _).congr_of_eventuallyEq heq).deriv
    have hlin : HasDerivAt (fun t => (2 * Real.pi / 3) * (2 * x i + 2 * t)) (4 * Real.pi / 3) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => 2 * x i + 2 * t) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x i)
      have h1 := h0.const_mul (2 * Real.pi / 3)
      rw [show (2 * Real.pi / 3) * 2 = 4 * Real.pi / 3 by ring] at h1
      exact h1
    exact hlin.congr_of_eventuallyEq hderiv_near
  have hge := hall D OMA_mo_233782.φ hOpen hSC hVol hCD hTend hLapOut hLapIn
  have hbound : ∫ x in closure D, OMA_mo_233782.φ x ≤
      -(4 * Real.pi / 3) * OMA_mo_233782.R ^ 2 := by
    rw [hClos]
    have hcont : Continuous OMA_mo_233782.φ := hCD.continuous
    have hint1 : IntegrableOn OMA_mo_233782.φ (Metric.closedBall (0 : OMA_mo_233782.E3) OMA_mo_233782.R) volume :=
      hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 OMA_mo_233782.R)
    have hint2 : IntegrableOn (fun _ : OMA_mo_233782.E3 => -(4 * Real.pi / 3) * OMA_mo_233782.R ^ 2)
        (Metric.closedBall (0 : OMA_mo_233782.E3) OMA_mo_233782.R) volume :=
      continuousOn_const.integrableOn_compact (isCompact_closedBall 0 OMA_mo_233782.R)
    have hmono : ∫ x in Metric.closedBall (0 : OMA_mo_233782.E3) OMA_mo_233782.R, OMA_mo_233782.φ x ≤
        ∫ _ in Metric.closedBall (0 : OMA_mo_233782.E3) OMA_mo_233782.R,
          -(4 * Real.pi / 3) * OMA_mo_233782.R ^ 2 := by
      refine setIntegral_mono_on hint1 hint2 measurableSet_closedBall fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hns : OMA_mo_233782.nrmSq x ≤ OMA_mo_233782.R ^ 2 := by
        rw [OMA_mo_233782.nrmSq_eq_norm_sq]
        exact sq_le_sq' (by linarith [norm_nonneg x, OMA_mo_233782.R_pos]) hx
      simp only [OMA_mo_233782.φ, OMA_mo_233782.f, if_pos hns]
      nlinarith [Real.pi_pos]
    refine hmono.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
    have hvol_real : volume.real (Metric.closedBall (0 : OMA_mo_233782.E3) OMA_mo_233782.R) = 1 := by
      rw [Measure.real, ← hClos, hVol, ENNReal.toReal_one]
    rw [hvol_real, one_mul]
  have hrhs : (4 * Real.pi / 3) * OMA_mo_233782.R ^ 2 = (4 * Real.pi / 3) ^ (1 / 3 : ℝ) := by
    have hR2 : OMA_mo_233782.R ^ 2 = (4 * Real.pi / 3) ^ (-(2 / 3 : ℝ)) := by
      unfold OMA_mo_233782.R
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (3 : ℝ) / (4 * Real.pi) = (4 * Real.pi / 3)⁻¹ by field_simp [Real.pi_pos.ne'],
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      congr 1
      norm_num
    rw [hR2]
    conv_lhs => lhs; rw [← Real.rpow_one (4 * Real.pi / 3)]
    rw [← Real.rpow_add (by positivity)]
    norm_num
  have hpos : 0 < (4 * Real.pi / 3) ^ (1 / 3 : ℝ) := by positivity
  linarith [hge, hbound, hrhs]
