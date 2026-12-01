import OMAStatements.S_mo_348620

noncomputable section

namespace DixonProof

open OMA.S_mo_348620 Complex Filter Set Metric
open scoped Topology

lemma radical_pow {n : ℕ} (hn : n ≠ 0) (z : ℂ) : radical n z ^ n = z := by
  rw [radical,← Complex.cpow_mul_nat,one_div_mul_cancel (by exact_mod_cast hn : (n:ℂ) ≠ 0),Complex.cpow_one]

lemma radical_one (n : ℕ) : radical n 1 = 1 := Complex.one_cpow _

lemma radical_diff {n : ℕ} {z : ℂ} (hz : z ∈ slitPlane) : DifferentiableAt ℂ (radical n) z :=
  differentiableAt_id.cpow_const hz

lemma ord_zero (a : ℂ) : ordinate a 0 = 1 := by
  simp [ordinate,cardano,radical_one]

lemma ord_coord (a : ℂ) :
    ContinuousAt (ordinate a) 0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), z^3+(ordinate a z)^3-3*a*z*ordinate a z = 1 := by
  let D := fun z : ℂ => (1-z^3)^2-4*(a*z)^3
  let H := fun z : ℂ => (1-z^3+radical 2 (D z))/2
  have D0 : D 0 = 1 := by simp [D]
  have H0 : H 0 = 1 := by norm_num [H,D0,radical_one]
  have cD : ContinuousAt D 0 := by dsimp [D]; fun_prop
  have cH : ContinuousAt H 0 := by
    apply ContinuousAt.div_const
    apply ContinuousAt.add (by fun_prop)
    exact (radical_diff (D0 ▸ one_mem_slitPlane)).continuousAt.comp cD
  have c0 : cardano a 0 = 1 := by change radical 3 (H 0) = 1; rw [H0,radical_one]
  have cc : ContinuousAt (cardano a) 0 := (radical_diff (n := 3) (show H 0 ∈ slitPlane by rw [H0]; exact one_mem_slitPlane)).continuousAt.comp cH
  have cy : ContinuousAt (ordinate a) 0 :=
    cc.add ((continuousAt_const.mul continuousAt_id).div cc (c0 ▸ one_ne_zero))
  refine ⟨cy,?_⟩
  filter_upwards [cc.eventually_ne (c0 ▸ one_ne_zero)] with z hz
  let B := cardano a z
  have hB : B^3 = H z := radical_pow (by decide : 3 ≠ 0) _
  have hH : (H z)^2 - (1-z^3)*H z + (a*z)^3 = 0 := by
    dsimp [H]
    linear_combination (radical_pow (by decide : 2 ≠ 0) (D z)) / 4
  change z^3+(B+a*z/B)^3-3*a*z*(B+a*z/B) = 1
  apply (mul_left_inj' (pow_ne_zero 3 hz)).mp
  change (z^3+(B+a*z/B)^3-3*a*z*(B+a*z/B))*B^3 = 1*B^3
  rw [← hB] at hH
  field_simp [show B ≠ 0 from hz] <;> linear_combination hH

lemma ordinate_eq {a : ℂ} {y : ℂ → ℂ} (hy : ContinuousAt y 0) (hy0 : y 0 = 1)
    (eqn : ∀ᶠ z in 𝓝 (0:ℂ), z^3+(y z)^3-3*a*z*y z = 1) :
    y =ᶠ[𝓝 (0:ℂ)] ordinate a := by
  obtain ⟨cY,eY⟩ := ord_coord a
  have c : ContinuousAt (fun z => y z^2+y z*ordinate a z+(ordinate a z)^2-3*a*z) 0 := by fun_prop
  have nz := c.eventually_ne (show y 0^2+y 0*ordinate a 0+(ordinate a 0)^2-3*a*0 ≠ 0 by
    rw [hy0,ord_zero]; norm_num)
  filter_upwards [eqn,eY,nz] with z h1 h2 hn
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (y z-ordinate a z)*(y z^2+y z*ordinate a z+(ordinate a z)^2-3*a*z) = 0 by
    linear_combination h1-h2)).resolve_right hn

lemma weierstrass_eq {a x y : ℂ} (hs : x+y+a ≠ 0) (eqn : x^3+y^3-3*a*x*y=1) :
    (V a x y)^2 = cubic a (U a x y) := by
  have h : ((V a x y)^2-cubic a (U a x y))*(x+y+a)^3 =
      (4/3:ℂ)*((1+a^3)/3)^2*(x^3+y^3-3*a*x*y-1) := by
    unfold U V cubic
    field_simp [hs]
    ring
  rw [eqn,sub_self,mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hs))

lemma primitive {f : ℂ → ℂ} {c : ℂ}
    (h : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z) :
    ∀ᶠ z in 𝓝 c, HasDerivAt (fun w => wedgeIntegral c w f) (f z) z := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  have hd : DifferentiableOn ℂ f (ball c r) := fun z hz => (hb hz).differentiableWithinAt
  exact eventually_of_mem (ball_mem_nhds c hr) fun z hz =>
    hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn hz

lemma primitive_eq {f g d : ℂ → ℂ} {c : ℂ} (h0 : f c = g c)
    (h : ∀ᶠ z in 𝓝 c, HasDerivAt f (d z) z ∧ HasDerivAt g (d z) z) :
    f =ᶠ[𝓝 c] g := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp h
  have eq := isOpen_ball.eqOn_of_deriv_eq (convex_ball c r).isPreconnected
    (fun z hz => (hb hz).1.differentiableAt.differentiableWithinAt)
    (fun z hz => (hb hz).2.differentiableAt.differentiableWithinAt)
    (fun z hz => (hb hz).1.deriv.trans (hb hz).2.deriv.symm) (mem_ball_self hr) h0
  exact eventually_of_mem (ball_mem_nhds c hr) fun _ hz => eq hz

lemma cubic_deriv {a : ℂ} {y : ℂ → ℂ} {x : ℂ} (hy : DifferentiableAt ℂ y x)
    (eqn : ∀ᶠ z in 𝓝 x, z^3+(y z)^3-3*a*z*y z = 1) :
    (y x^2-a*x)*deriv y x = a*y x-x^2 := by
  have h := ((hasDerivAt_pow 3 x).add (hy.hasDerivAt.pow 3)).sub
    (((hasDerivAt_id x).const_mul (3*a)).mul hy.hasDerivAt)
  have hd := h.congr_of_eventuallyEq (eqn.mono fun _ hx => hx.symm)
  have dz := hd.unique (hasDerivAt_const x (1:ℂ))
  dsimp at dz
  linear_combination dz/3

lemma transform_deriv {a : ℂ} {y : ℂ → ℂ} {x : ℂ} (hy : DifferentiableAt ℂ y x)
    (eqn : ∀ᶠ z in 𝓝 x, z^3+(y z)^3-3*a*z*y z = 1) (hs : x+y x+a ≠ 0)
    (hden : y x^2-a*x ≠ 0) :
    HasDerivAt (fun z => U a z (y z)) (V a x (y x)/(y x^2-a*x)) x := by
  have dx := cubic_deriv hy eqn
  have h := (((hasDerivAt_const x ((1+a^3)/3)).div
    (((hasDerivAt_id x).add hy.hasDerivAt).add_const a) hs).sub_const (a^2/4))
  apply h.congr_deriv
  change (0*(x+y x+a) - (1+a^3)/3*(1+deriv y x))/(x+y x+a)^2 = _
  unfold V
  rw [div_div ((1+a^3)/3*(x-y x)) (x+y x+a) (y x^2-a*x)]
  apply (div_eq_div_iff (pow_ne_zero _ hs) (mul_ne_zero hs hden)).mpr
  linear_combination -((1+a^3)/3)*(x+y x+a)*dx

lemma nonsingular {a : ℂ} (ha : 1+a^3 ≠ 0) {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0)
    (hy0 : y 0 = 1) (eqn : ∀ᶠ z in 𝓝 (0:ℂ), z^3+(y z)^3-3*a*z*y z = 1) :
    (inverseDixon a y) =ᶠ[𝓝 (0:ℂ)] (fun z => weierstrassIntegral a (U a z (ordinate a z))) := by
  have hsa : (0:ℂ)+1+a ≠ 0 := by
    intro h
    have h' : a = -1 := by linear_combination h
    exact ha (by rw [h']; norm_num)
  let u0 := U a 0 1
  let v0 := V a 0 1
  have vne : v0 ≠ 0 := by
    unfold v0 V
    exact div_ne_zero (mul_ne_zero (div_ne_zero ha (by norm_num)) (by norm_num)) hsa
  have eq0 : cubic a u0 = v0^2 := (weierstrass_eq hsa (by norm_num)).symm
  let N := fun u => cubic a u/v0^2
  have N0 : N u0 = 1 := by simp [N,eq0,pow_ne_zero _ vne]
  have Nd : Differentiable ℂ N := by unfold N cubic; fun_prop
  let R := fun u => v0*radical 2 (N u)
  have R0 : R u0 = v0 := by simp [R,N0,radical_one]
  have ns : ∀ᶠ w in 𝓝 u0, N w ∈ slitPlane :=
    Nd.continuous.continuousAt (isOpen_slitPlane.mem_nhds (by rw [N0]; exact one_mem_slitPlane))
  have Rd : ∀ᶠ w in 𝓝 u0, DifferentiableAt ℂ R w :=
    ns.mono fun w hw => (differentiableAt_const v0).mul ((radical_diff hw).comp w (Nd w))
  have rne := Rd.self_of_nhds.continuousAt.eventually_ne (show R u0 ≠ 0 by rw [R0]; exact vne)
  have Wd : ∀ᶠ w in 𝓝 u0, HasDerivAt (weierstrassIntegral a) (1/R w) w :=
    primitive ((Rd.and rne).mono fun w hw => (differentiableAt_const (1:ℂ)).div hw.1 hw.2)
  let u := fun x => U a x (y x)
  let v := fun x => V a x (y x)
  have uc : ContinuousAt u 0 := by unfold u U; fun_prop (disch := simpa [hy0] using hsa)
  have vc : ContinuousAt v 0 := by unfold v V; fun_prop (disch := simpa [hy0] using hsa)
  have ueq : u 0 = u0 := by simp [u,u0,hy0]
  have veq : v 0 = v0 := by simp [v,v0,hy0]
  have ul : Tendsto u (𝓝 0) (𝓝 u0) := ueq ▸ uc.tendsto
  have rc : Tendsto (fun z => R (u z)) (𝓝 0) (𝓝 v0) :=
    R0 ▸ Rd.self_of_nhds.continuousAt.tendsto.comp ul
  have notneg : ∀ᶠ z in 𝓝 (0:ℂ), R (u z) ≠ -(v z) :=
    (rc.sub ((veq ▸ vc.tendsto).neg)).eventually_ne (by intro h; apply vne; linear_combination h/2) |>.mono
      (fun _ h => sub_ne_zero.mp h)
  have hsum : ∀ᶠ z in 𝓝 (0:ℂ), z+y z+a ≠ 0 :=
    ((continuousAt_id.add hy.continuousAt).add continuousAt_const).eventually_ne (by simpa [hy0] using hsa)
  have den : ∀ᶠ z in 𝓝 (0:ℂ), y z^2-a*z ≠ 0 :=
    ((hy.continuousAt.pow 2).sub (continuousAt_const.mul continuousAt_id)).eventually_ne (by simp [hy0])
  have yd := hy.eventually_analyticAt.mono fun z hz => hz.differentiableAt
  have Id : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt (inverseDixon a y) (1/(y z^2-a*z)) z :=
    primitive ((yd.and den).mono fun z hz => (differentiableAt_const (1:ℂ)).div
      ((hz.1.pow 2).sub ((differentiableAt_const a).mul differentiableAt_id)) hz.2)
  have vnon : ∀ᶠ z in 𝓝 (0:ℂ), v z ≠ 0 := vc.eventually_ne (by rw [veq]; exact vne)
  have loc : (inverseDixon a y) =ᶠ[𝓝 (0:ℂ)] fun z => weierstrassIntegral a (u z) := by
    apply primitive_eq (d := fun z => 1/(y z^2-a*z))
    · simp [inverseDixon,weierstrassIntegral,ueq,u0,wedgeIntegral]
    filter_upwards [ul Wd,Id,yd,eqn.eventually_nhds,hsum,den,notneg,vnon] with z hW hI hdy hE hS hD hneg hv
    have hsq := weierstrass_eq hS hE.self_of_nhds
    have hh : R (u z)^2 = v z^2 := by
      rw [show R (u z) = v0*radical 2 (N (u z)) from rfl,mul_pow,radical_pow (by decide)]
      change v0^2*(cubic a (u z)/v0^2) = v z^2
      rw [← hsq]
      field_simp <;> rfl
    have eqv := (sq_eq_sq_iff_eq_or_eq_neg.mp hh).resolve_right hneg
    change HasDerivAt (weierstrassIntegral a) (1/R (u z)) (u z) at hW
    have hder := hW.comp z (transform_deriv hdy hE hS hD)
    refine ⟨hI,?_⟩
    apply hder.congr_deriv
    rw [eqv]
    change 1/v z*(v z/(y z^2-a*z)) = 1/(y z^2-a*z)
    field_simp
  filter_upwards [loc,ordinate_eq hy.continuousAt hy0 eqn] with z h l
  simpa [u,l] using h

lemma degenerate {a : ℂ} (ha : 1+a^3 = 0) {y : ℂ → ℂ} (hy : AnalyticAt ℂ y 0)
    (hy0 : y 0 = 1) (eqn : ∀ᶠ z in 𝓝 (0:ℂ), z^3+(y z)^3-3*a*z*y z = 1) :
    (inverseDixon a y) =ᶠ[𝓝 (0:ℂ)] logIntegral a := by
  have an : a ≠ 0 := by intro h; simp [h] at ha
  let b := radical 2 (-3)
  let r : ℂ := (-1+b)/2
  let s : ℂ := (-1-b)/2
  have bs : b^2 = -3 := radical_pow (by decide : 2 ≠ 0) _
  have ns : r-s ≠ 0 := by
    intro h
    have bz : b = 0 := by dsimp [r,s] at h; linear_combination h
    rw [bz] at bs
    norm_num at bs
  have sm : r+s = -1 := by dsimp [r,s]; ring
  have pr : r*s = 1 := by dsimp [r,s]; linear_combination -bs/4
  let w := fun z : ℂ => 1+a*z
  have wc : ContinuousAt w 0 := by dsimp [w]; fun_prop
  have weq : ∀ᶠ z in 𝓝 (0:ℂ), z^3+(w z)^3-3*a*z*w z = 1 :=
    .of_forall fun z => by dsimp [w]; linear_combination z^3*ha
  have yw := (ordinate_eq hy.continuousAt hy0 eqn).trans (ordinate_eq wc (by simp [w]) weq).symm
  let G := fun (k z : ℂ) => 1-k*a*z
  have gd (k z : ℂ) : HasDerivAt (G k) (-(k*a)) z := by
    exact ((hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul (k*a))).congr_deriv (by ring)
  have sl (k : ℂ) : ∀ᶠ z in 𝓝 (0:ℂ), G k z ∈ slitPlane :=
    (gd k 0).continuousAt (isOpen_slitPlane.mem_nhds (by simp [G]))
  have den : ∀ᶠ z in 𝓝 (0:ℂ), y z^2-a*z ≠ 0 :=
    ((hy.continuousAt.pow 2).sub (continuousAt_const.mul continuousAt_id)).eventually_ne (by simp [hy0])
  have yd := hy.eventually_analyticAt.mono fun z hz => hz.differentiableAt
  have Id : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt (inverseDixon a y) (1/(y z^2-a*z)) z :=
    primitive ((yd.and den).mono fun z hz => (differentiableAt_const (1:ℂ)).div
      ((hz.1.pow 2).sub ((differentiableAt_const a).mul differentiableAt_id)) hz.2)
  apply primitive_eq (d := fun z => 1/(y z^2-a*z))
  · simp [inverseDixon,wedgeIntegral,logIntegral]
  filter_upwards [Id,sl r,sl s,yw,den] with z hz hr hs heq hd
  have g1 := (Complex.hasDerivAt_log hs).comp z (gd s z)
  have g2 := (Complex.hasDerivAt_log hr).comp z (gd r z)
  refine ⟨hz,((g1.sub g2).div_const (a*(r-s))).congr_deriv ?_⟩
  have prod : G r z * G s z = y z^2-a*z := by
    rw [heq]
    dsimp [G,w]
    linear_combination -(a*z)*sm+(a*z)^2*pr
  rw [← prod]
  field_simp [slitPlane_ne_zero hr,slitPlane_ne_zero hs,an,ns]
  dsimp [G]
  ring

end DixonProof

end

open OMA.S_mo_348620 DixonProof in
theorem OMA.solution : type_of% @OMA.S_mo_348620.main := by
  intro a y hy h0 eqn
  by_cases h : 1+a^3 = 0
  · simpa only [if_pos h] using degenerate h hy h0 eqn
  · simpa only [if_neg h] using nonsingular h hy h0 eqn
