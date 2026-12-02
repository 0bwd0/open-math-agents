import OMAStatements.S_mo_328488

open OMA.S_mo_328488 Matrix Complex Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328488.main) := by
  intro h
  let s : ℝ := Real.sqrt 3
  have hs : s^2=3 := Real.sq_sqrt (by norm_num)
  have hs' : (s:ℂ)^2=3 := by exact_mod_cast hs
  have hn : (s:ℂ) ≠ 0 := by dsimp [s]; norm_num
  let w := (-1+(s:ℂ)*I)/2
  have hw : phase 3 = w := by
    have e : 2*(Real.pi:ℂ)/3 = ((Real.pi-Real.pi/3 : ℝ):ℂ) := by push_cast; ring
    change cexp (2*(Real.pi:ℂ)/3*I) = w
    rw [e]
    simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
    dsimp [w,s]; push_cast; ring
  have ww : w^2 = (-1-(s:ℂ)*I)/2 := by
    dsimp [w]; linear_combination (I^2/4)*hs' + (3/4:ℂ)*I_sq
  have cube : w^3 = 1 := by
    rw [pow_succ,ww]; dsimp [w]
    linear_combination -(I^2/4)*hs' - (3/4:ℂ)*I_sq
  have wc : (w^2)^3 = 1 := by rw [← pow_mul,show 2*3=3*2 by decide,pow_mul,cube,one_pow]
  have sf0 : (I/(s:ℂ))*(1+w^2+w^2)=1 := by
    rw [ww]; field_simp [hn]; linear_combination -(s:ℂ)*I_sq*2
  have sf1 : (I/(s:ℂ))*(2+w)=w := by
    dsimp [w]; field_simp [hn]; linear_combination -I*hs' + (s:ℂ)*I_sq
  let u (k : Fin 3) : ℂ := if k=0 then 1 else w^2
  let U (k : Fin 3) : Square 3 := u k • 1
  have hp (z : ℂ) (hz : z^3=1) : (z • (1:Square 3))^3 = 1 := by
    rw [smul_pow,hz]; simp
  have pow (k) : U k^3=1 := by apply hp; dsimp [u]; split <;> simp_all
  have four (l : Fin 3) : ((cexp ((Real.pi:ℂ)/(2:ℝ)*I)/(Real.sqrt 3:ℂ)) •
      (∑ k : Fin 3, phase 3 ^ (k.val*l.val) • U k))^3 = (1 : Square 3) := by
    rw [show ((2:ℝ):ℂ)=2 by norm_num,Complex.exp_pi_div_two_mul_I,hw]
    change ((I/(s:ℂ)) • (∑ k : Fin 3, w^(k.val*l.val) • (u k • (1:Square 3))))^3=1
    simp_rw [smul_smul]
    rw [← Finset.sum_smul,smul_smul]
    apply hp
    have e1 : w*w^2=1 := by linear_combination cube
    have e2 : w^2*w^2=w := by linear_combination w*cube
    have e4 : w^4=w := by linear_combination w*cube
    fin_cases l <;> norm_num [Fin.sum_univ_succ,u,Fin.val_succ,e1,e2,e4] <;>
      first | convert (one_pow 3 : (1:ℂ)^3=1) using 2 <;> linear_combination sf0 |
        convert cube using 2 <;> linear_combination sf1
  obtain ⟨P,hl,hr,eq,_⟩ := h 3 (by decide) 2 U (by norm_num) pow four
  have e := congrArg (fun A : Square 3 => Pᴴ * A * P) eq
  change Pᴴ * (w^2 • 1) * P = Pᴴ * (P * diagonal (fun j : Fin 3 => phase 3^j.val) * Pᴴ) * P at e
  simp only [Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,← Matrix.mul_assoc,hl] at e
  rw [Matrix.mul_assoc,hl,mul_one] at e
  have a := congrFun (congrFun e 0) 0
  change (w^2 * 1) = (diagonal (fun j : Fin 3 => phase 3^j.val)) 0 0 at a
  simp only [mul_one,diagonal_apply_eq,Fin.val_zero,pow_zero] at a
  rw [ww] at a
  have re := congrArg Complex.re a
  norm_num [Complex.div_re,Complex.mul_re] at re
