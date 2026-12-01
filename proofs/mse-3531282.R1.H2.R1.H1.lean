import OMAReductions.R_mse_3531282_R1_H2_R1

/-!
The translated polar image fits through 14/25. For small angles, bound the
cosine of the original angle from above by its degree-four Taylor polynomial
and the cosine of the enlarged angle from below by its degree-ten polynomial.
On each rational parameter interval, certify the remaining degree-seven
polynomial by an interval substitution with nonnegative coefficients.
-/

open Real Set
namespace PolarBoundary

private lemma integrate_nonneg {f g : ℝ → ℝ} (at_zero : 0 ≤ f 0)
    (hf : Differentiable ℝ f) (hg : ∀ x, deriv f x = g x) (hgpos : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici (0:ℝ)) hf.continuous.continuousOn hf.differentiableOn
    (fun x hx => by rw [hg]; exact hgpos x (interior_subset hx))
  exact fun x hx => at_zero.trans (hm (by simp) hx hx)

private theorem t0 (x : ℝ) (_ : 0 ≤ x) : 0 ≤ 1-cos x := sub_nonneg.mpr (cos_le_one _)

private theorem t1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x) - sin x := by
  apply integrate_nonneg (f := fun x : ℝ => (x) - sin x) (g := fun x : ℝ => (1) - cos x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub]
    all_goals ring
  · exact t0

private theorem t2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2) := by
  apply integrate_nonneg (f := fun x : ℝ => cos x - (1 - x^2/2)) (g := fun x : ℝ => (x) - sin x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t1

private theorem t3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6) := by
  apply integrate_nonneg (f := fun x : ℝ => sin x - (x - x^3/6)) (g := fun x : ℝ => cos x - (1 - x^2/2))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t2

private theorem t4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24) - cos x := by
  apply integrate_nonneg (f := fun x : ℝ => (1 - x^2/2 + x^4/24) - cos x) (g := fun x : ℝ => sin x - (x - x^3/6))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t3

private theorem t5 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120) - sin x := by
  apply integrate_nonneg (f := fun x : ℝ => (x - x^3/6 + x^5/120) - sin x) (g := fun x : ℝ => (1 - x^2/2 + x^4/24) - cos x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t4

private theorem t6 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
  apply integrate_nonneg (f := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720)) (g := fun x : ℝ => (x - x^3/6 + x^5/120) - sin x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t5

private theorem t7 : ∀ x : ℝ, 0 ≤ x → 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
  apply integrate_nonneg (f := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040)) (g := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t6

private theorem t8 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x := by
  apply integrate_nonneg (f := fun x : ℝ => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x) (g := fun x : ℝ => sin x - (x - x^3/6 + x^5/120 - x^7/5040))
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t7

private theorem t9 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x := by
  apply integrate_nonneg (f := fun x : ℝ => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x) (g := fun x : ℝ => (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320) - cos x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t8

private theorem t10 : ∀ x : ℝ, 0 ≤ x → 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800) := by
  apply integrate_nonneg (f := fun x : ℝ => cos x - (1 - x^2/2 + x^4/24 - x^6/720 + x^8/40320 - x^10/3628800)) (g := fun x : ℝ => (x - x^3/6 + x^5/120 - x^7/5040 + x^9/362880) - sin x)
  · norm_num
  · fun_prop
  · intro x
    simp (disch := fun_prop) [deriv_fun_sub, deriv_fun_add, deriv_fun_pow, div_eq_mul_inv]
    all_goals ring
  · exact t9

private noncomputable def upRadius (b x : ℝ) := 2*b*(1000001/1000000)*(1-x/2+x^2/24)
private noncomputable def lowCos (k x : ℝ) :=
  let w := k^2*x
  1-w/2+w^2/24-w^3/720+w^4/40320-w^5/3628800
private noncomputable def slack (b k d x : ℝ) :=
  let u := upRadius b x
  1-u^2+2*d*u*lowCos k x-d^2
private theorem parameterize {a b x : ℝ} (ha : a ≤ x) (hb : x < b) :
    ∃ y : ℝ, 0 ≤ y ∧ x = (a+b*y)/(1+y) := by
  let y := (x-a)/(b-x)
  have h : 0 ≤ y := div_nonneg (sub_nonneg.mpr ha) (sub_pos.mpr hb).le
  refine ⟨y,h,?_⟩
  apply (eq_div_iff (show 1+y ≠ 0 by positivity)).2
  have hrel : y*(b-x) = x-a := by dsimp [y]; field_simp [(sub_pos.mpr hb).ne']
  linarith only [hrel]

private theorem b1c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/200)) : 0 ≤ slack (109/200) (10000/2809) (13/100) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b1c1 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (109/200) (10000/2809) (13/100) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band1 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (109/200) (10000/2809) (13/100) x := by
  by_cases h0 : x < (63/200)
  · exact b1c0 (by linarith) h0
  exact b1c1 (by linarith) hhi

private theorem b2c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (553/1000) (40000/11881) (7/50) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b2c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (553/1000) (40000/11881) (7/50) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b2c2 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (553/1000) (40000/11881) (7/50) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band2 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (553/1000) (40000/11881) (7/50) x := by
  by_cases h0 : x < (63/400)
  · exact b2c0 (by linarith) h0
  by_cases h1 : x < (63/200)
  · exact b2c1 (by linarith) h1
  exact b2c2 (by linarith) hhi

private theorem b3c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (557/1000) (1000000/305809) (29/200) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b3c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (557/1000) (1000000/305809) (29/200) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b3c2 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (557/1000) (1000000/305809) (29/200) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band3 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (557/1000) (1000000/305809) (29/200) x := by
  by_cases h0 : x < (63/400)
  · exact b3c0 (by linarith) h0
  by_cases h1 : x < (63/200)
  · exact b3c1 (by linarith) h1
  exact b3c2 (by linarith) hhi

private theorem b4c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b4c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (189/800)) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b4c2 {x : ℝ} (hl : (189/800) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b4c3 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band4 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (559/1000) (1000000/310249) (37/250) x := by
  by_cases h0 : x < (63/400)
  · exact b4c0 (by linarith) h0
  by_cases h1 : x < (189/800)
  · exact b4c1 (by linarith) h1
  by_cases h2 : x < (63/200)
  · exact b4c2 (by linarith) h2
  exact b4c3 (by linarith) hhi

private theorem b5c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b5c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (189/800)) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b5c2 {x : ℝ} (hl : (189/800) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b5c3 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band5 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (5597/10000) (1000000/312481) (149/1000) x := by
  by_cases h0 : x < (63/400)
  · exact b5c0 (by linarith) h0
  by_cases h1 : x < (189/800)
  · exact b5c1 (by linarith) h1
  by_cases h2 : x < (63/200)
  · exact b5c2 (by linarith) h2
  exact b5c3 (by linarith) hhi

private theorem b6c0 {x : ℝ} (hl : 0 ≤ x) (hh : x < (63/400)) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b6c1 {x : ℝ} (hl : (63/400) ≤ x) (hh : x < (189/800)) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b6c2 {x : ℝ} (hl : (189/800) ≤ x) (hh : x < (63/200)) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem b6c3 {x : ℝ} (hl : (63/200) ≤ x) (hh : x < (63/100)) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  obtain ⟨y,hy,rfl⟩ := parameterize hl hh
  have hp : 0 < 1+y := by positivity
  unfold slack upRadius lowCos
  dsimp only
  field_simp
  ring_nf
  positivity

private theorem band6 {x : ℝ} (hlo : 0 ≤ x) (hhi : x < 63/100) : 0 ≤ slack (14/25) (100000000/31326409) (3/20) x := by
  by_cases h0 : x < (63/400)
  · exact b6c0 (by linarith) h0
  by_cases h1 : x < (189/800)
  · exact b6c1 (by linarith) h1
  by_cases h2 : x < (63/200)
  · exact b6c2 (by linarith) h2
  exact b6c3 (by linarith) hhi

set_option maxHeartbeats 800000 in
private theorem fit_band {s t a b k d : ℝ} (ha : 0<a) (hlo : a ≤ s) (hhi : s ≤ b)
    (hb : b ≤ 14/25) (hkpos : 0 < k) (hk4 : k ≤ 4) (hka : k*a^2=1)
    (hprod : s*t=1) (hd : 0 ≤ d) (hd15 : d ≤ 15/100)
    (certificate : ∀ x : ℝ, 0 ≤ x → x < 63/100 → 0 ≤ slack b k d x) :
    ∀ θ ∈ Set.Icc (-(π/2)) (π/2),
      let R := 2*s*(1000001/1000000)*cos θ
      R^2 - 2*d*R*cos ((t/s)*θ) + d^2 ≤ 1 := by
  intro θ hθ
  have hs : 0 < s := lt_of_lt_of_le ha hlo
  have ht : 0 < t := by by_contra! hf; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hf]
  have hts : t/s ≤ k := by
    have hsq := mul_self_le_mul_self ha.le hlo
    have hm : 1 ≤ k*s^2 := by nlinarith [mul_nonneg hkpos.le (sub_nonneg.mpr hsq)]
    have hts1 : t ≤ k*s := by
      apply (mul_le_mul_iff_left₀ hs).mp
      nlinarith only [hm,hprod]
    exact (div_le_iff₀ hs).2 hts1
  let z := |θ|
  have hz : 0 ≤ z := abs_nonneg _
  have hzlim : z ≤ π/2 := abs_le.mpr hθ
  have he : cos θ = cos z := (Real.cos_abs _).symm
  have hek : cos ((t/s)*θ) = cos ((t/s)*z) := by
    rw [← Real.cos_abs ((t/s)*θ), abs_mul, abs_of_nonneg (div_nonneg ht.le hs.le)]
  dsimp only
  rw [he,hek]
  let q := 2*s*(1000001/1000000)*cos z
  change q^2-2*d*q*cos ((t/s)*z)+d^2 ≤ 1
  have hcos : 0 ≤ cos z := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hzlim⟩
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hdd : d^2 ≤ 1 := by nlinarith [mul_self_le_mul_self hd hd15]
  by_cases hlarge : π/4 ≤ z
  · have htr := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos] : z ≤ π) hlarge
    rw [Real.cos_pi_div_four] at htr
    have hsqrt := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have h71 : cos z ≤ 71/100 := by nlinarith [Real.sqrt_nonneg 2]
    have hqsmall : q ≤ 4/5 := by
      have H := mul_le_mul (le_trans hhi hb) h71 hcos (by norm_num : (0:ℝ) ≤ 14/25)
      dsimp [q]; linarith
    have hbase := Real.neg_one_le_cos ((t/s)*z)
    have H := mul_nonneg (mul_nonneg hd hq) (show 0 ≤ 1+cos ((t/s)*z) by linarith)
    nlinarith [mul_self_le_mul_self (add_nonneg hq hd) (show q+d ≤ 1 by linarith)]
  · have hsmall : z ≤ π/4 := le_of_not_ge hlarge
    have hzz : z^2 < 63/100 := by
      have hbound : z ≤ 315/400 := by linarith [Real.pi_lt_d2]
      nlinarith [mul_self_le_mul_self hz hbound]
    have hc10 := t10 (k*z) (mul_nonneg hkpos.le hz)
    have hlow : lowCos k (z^2) ≤ cos (k*z) := by
      dsimp [lowCos]
      linarith only [hc10]
    have hkz : k*z ≤ π := by nlinarith [mul_nonneg (sub_nonneg.mpr hk4) hz]
    have hccomp := Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (div_nonneg ht.le hs.le) hz) hkz
      (mul_le_mul_of_nonneg_right hts hz)
    have hL := hlow.trans hccomp
    have ht4 := t4 z hz
    have hpol : cos z ≤ 1-z^2/2+(z^2)^2/24 := by nlinarith
    have hu : q ≤ upRadius b (z^2) := by
      have H := mul_le_mul hhi hpol hcos (hhi.trans_lt' hs).le
      unfold q upRadius
      linarith only [H]
    let u := upRadius b (z^2)
    let l := lowCos k (z^2)
    have end_bound : u^2-2*d*u*l+d^2 ≤ 1 := by
      have cert := certificate (z^2) (sq_nonneg _) hzz
      change 0 ≤ 1-u^2+2*d*u*l-d^2 at cert
      linarith
    have hqU : q ≤ u := hu
    have hdiff := mul_nonneg (mul_nonneg hd hq) (sub_nonneg.mpr hL)
    change 0 ≤ d*q*(cos ((t/s)*z)-l) at hdiff
    by_cases h : q ≤ 2*d*l
    · nlinarith only [hdd,hdiff,mul_nonneg hq (sub_nonneg.mpr h)]
    · nlinarith only [end_bound,hdiff,mul_nonneg (sub_nonneg.mpr hqU) (show 0 ≤ u+q-2*d*l by linarith only [h,hqU,hq])]

end PolarBoundary

open PolarBoundary in
theorem OMA.solution : OMA.R_mse_3531282_R1_H2_R1.H1 := by
  intro s t lo hi hst
  by_cases h1 : s ≤ (109/200)
  · refine ⟨1000001/1000000, (13/100), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (53/100)) (b := (109/200)) (k := (10000/2809)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band1 hx hlim
  by_cases h2 : s ≤ (553/1000)
  · refine ⟨1000001/1000000, (7/50), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (109/200)) (b := (553/1000)) (k := (40000/11881)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band2 hx hlim
  by_cases h3 : s ≤ (557/1000)
  · refine ⟨1000001/1000000, (29/200), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (553/1000)) (b := (557/1000)) (k := (1000000/305809)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band3 hx hlim
  by_cases h4 : s ≤ (559/1000)
  · refine ⟨1000001/1000000, (37/250), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (557/1000)) (b := (559/1000)) (k := (1000000/310249)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band4 hx hlim
  by_cases h5 : s ≤ (5597/10000)
  · refine ⟨1000001/1000000, (149/1000), by norm_num, by norm_num, ?_⟩
    apply fit_band (a := (559/1000)) (b := (5597/10000)) (k := (1000000/312481)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
    exact fun x hx hlim => band5 hx hlim
  refine ⟨1000001/1000000, (3/20), by norm_num, by norm_num, ?_⟩
  apply fit_band (a := (5597/10000)) (b := (14/25)) (k := (100000000/31326409)) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hst (by norm_num) (by norm_num)
  exact fun x hx hlim => band6 hx hlim
