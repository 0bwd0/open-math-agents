import OMAStatements.S_mo_24748

namespace OMA.P_mo_24748

/-- The radial factor minus 3. With z = y 0 + i y 1 and w = y 2 + i y 3 this is
Re z + Re (w ^ 2), a function that is not constant on any Hopf circle. -/
def uu (y : Fin 4 → ℝ) : ℝ := y 0 + y 2 * y 2 - y 3 * y 3

/-- The last coordinate of the immersion. Its derivative along the Hopf vector field is
6 |z|^2 + 24 |w|^4 - 12 (derivative of uu along the Hopf field)^2. -/
def vv (y : Fin 4 → ℝ) : ℝ :=
  y 0 * (6 * y 1 - 32 * (y 2 * y 3)) + y 1 * (32 * (y 2 * y 2 - y 3 * y 3))
    + 24 * ((y 2 * y 3) * (y 2 * y 2 - y 3 * y 3))

/-- The immersion: ((3 + uu) * hopf, vv). -/
def F (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(3 + uu y) * (2 * (y 0 * y 2 + y 1 * y 3)),
    (3 + uu y) * (2 * (y 1 * y 2 - y 0 * y 3)),
    (3 + uu y) * (y 0 * y 0 + y 1 * y 1 - y 2 * y 2 - y 3 * y 3),
    vv y]

theorem alg (a b c d p q r s : ℝ) (hs : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1)
    (ht : a * p + b * q + c * r + d * s = 0)
    (E0 : (3 + a + c ^ 2 - d ^ 2) * (2 * (p * c + a * r + q * d + b * s))
      + 2 * (a * c + b * d) * (p + 2 * c * r - 2 * d * s) = 0)
    (E1 : (3 + a + c ^ 2 - d ^ 2) * (2 * (q * c + b * r - p * d - a * s))
      + 2 * (b * c - a * d) * (p + 2 * c * r - 2 * d * s) = 0)
    (E2 : (3 + a + c ^ 2 - d ^ 2) * (2 * (a * p + b * q - c * r - d * s))
      + (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * (p + 2 * c * r - 2 * d * s) = 0)
    (E3 : (6 * b - 32 * c * d) * p + (6 * a + 32 * c ^ 2 - 32 * d ^ 2) * q
      + (-32 * a * d + 64 * b * c + 72 * c ^ 2 * d - 24 * d ^ 3) * r
      + (-32 * a * c - 64 * b * d + 24 * c ^ 3 - 72 * c * d ^ 2) * s = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  have hA : p + 2 * c * r - 2 * d * s = 0 := by
    linear_combination 2 * (a * c + b * d) * E0 + 2 * (b * c - a * d) * E1
      + (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * E2
      - (p + 2 * c * r - 2 * d * s) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + 1) * hs
      - 2 * (3 + a + c ^ 2 - d ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * ht
  have hR : 0 < 3 + a + c ^ 2 - d ^ 2 := by
    nlinarith [sq_nonneg (2 * a + 1), sq_nonneg b, sq_nonneg c]
  have hB0 : 2 * (p * c + a * r + q * d + b * s) = 0 := by
    have h : (3 + a + c ^ 2 - d ^ 2) * (2 * (p * c + a * r + q * d + b * s)) = 0 := by
      linear_combination E0 - 2 * (a * c + b * d) * hA
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact h
  have hB1 : 2 * (q * c + b * r - p * d - a * s) = 0 := by
    have h : (3 + a + c ^ 2 - d ^ 2) * (2 * (q * c + b * r - p * d - a * s)) = 0 := by
      linear_combination E1 - 2 * (b * c - a * d) * hA
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact h
  have hB2 : 2 * (a * p + b * q - c * r - d * s) = 0 := by
    have h : (3 + a + c ^ 2 - d ^ 2) * (2 * (a * p + b * q - c * r - d * s)) = 0 := by
      linear_combination E2 - (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) * hA
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact h
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = -b * p + a * q - d * r + c * s := ⟨_, rfl⟩
  have key : (p + l * b) ^ 2 + (q - l * a) ^ 2 + (r + l * d) ^ 2 + (s - l * c) ^ 2 = 0 := by
    subst hl
    linear_combination (2 * (p * c + a * r + q * d + b * s) * hB0
      + 2 * (q * c + b * r - p * d - a * s) * hB1
      + 2 * (a * p + b * q - c * r - d * s) * hB2) / 4
      + ((-b * p + a * q - d * r + c * s) ^ 2 - (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2)) * hs
  have ep : p + l * b = 0 := by
    have : (p + l * b) ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      linarith [sq_nonneg (p + l * b), sq_nonneg (q - l * a), sq_nonneg (r + l * d),
        sq_nonneg (s - l * c)]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have eq : q - l * a = 0 := by
    have : (q - l * a) ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      linarith [sq_nonneg (p + l * b), sq_nonneg (q - l * a), sq_nonneg (r + l * d),
        sq_nonneg (s - l * c)]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have er : r + l * d = 0 := by
    have : (r + l * d) ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      linarith [sq_nonneg (p + l * b), sq_nonneg (q - l * a), sq_nonneg (r + l * d),
        sq_nonneg (s - l * c)]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have es : s - l * c = 0 := by
    have : (s - l * c) ^ 2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      linarith [sq_nonneg (p + l * b), sq_nonneg (q - l * a), sq_nonneg (r + l * d),
        sq_nonneg (s - l * c)]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hXu : l * (b + 4 * c * d) = 0 := by
    linear_combination (-1) * hA + ep + 2 * c * er - 2 * d * es
  have hXv : l * (6 * (a ^ 2 + b ^ 2) + 24 * (c ^ 2 + d ^ 2) ^ 2
      - 12 * (b + 4 * c * d) ^ 2) = 0 := by
    linear_combination E3 - (6 * b - 32 * c * d) * ep - (6 * a + 32 * c ^ 2 - 32 * d ^ 2) * eq
      - (-32 * a * d + 64 * b * c + 72 * c ^ 2 * d - 24 * d ^ 3) * er
      - (-32 * a * c - 64 * b * d + 24 * c ^ 3 - 72 * c * d ^ 2) * es
  by_cases h0 : l = 0
  · rw [h0] at ep eq er es
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · exfalso
    have h1 : b + 4 * c * d = 0 := by
      rcases mul_eq_zero.mp hXu with h | h
      · exact absurd h h0
      · exact h
    have h2 : 6 * (a ^ 2 + b ^ 2) + 24 * (c ^ 2 + d ^ 2) ^ 2
        - 12 * (b + 4 * c * d) ^ 2 = 0 := by
      rcases mul_eq_zero.mp hXv with h | h
      · exact absurd h h0
      · exact h
    rw [h1] at h2
    have h3 : a ^ 2 + b ^ 2 = 0 := by
      apply le_antisymm _ (by positivity)
      linarith [sq_nonneg (c ^ 2 + d ^ 2)]
    have h4 : (c ^ 2 + d ^ 2) ^ 2 = 0 := by
      linarith
    have h5 : c ^ 2 + d ^ 2 = 0 := pow_eq_zero_iff (by norm_num) |>.mp h4
    linarith

theorem derivs (x w : Fin 4 → ℝ) (hw : fderiv ℝ F x w = 0) (hF : DifferentiableAt ℝ F x) :
    ((3 + x 0 + x 2 ^ 2 - x 3 ^ 2) * (2 * (w 0 * x 2 + x 0 * w 2 + w 1 * x 3 + x 1 * w 3))
      + 2 * (x 0 * x 2 + x 1 * x 3) * (w 0 + 2 * x 2 * w 2 - 2 * x 3 * w 3) = 0) ∧
    ((3 + x 0 + x 2 ^ 2 - x 3 ^ 2) * (2 * (w 1 * x 2 + x 1 * w 2 - w 0 * x 3 - x 0 * w 3))
      + 2 * (x 1 * x 2 - x 0 * x 3) * (w 0 + 2 * x 2 * w 2 - 2 * x 3 * w 3) = 0) ∧
    ((3 + x 0 + x 2 ^ 2 - x 3 ^ 2) * (2 * (x 0 * w 0 + x 1 * w 1 - x 2 * w 2 - x 3 * w 3))
      + (x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) * (w 0 + 2 * x 2 * w 2 - 2 * x 3 * w 3) = 0) ∧
    ((6 * x 1 - 32 * x 2 * x 3) * w 0 + (6 * x 0 + 32 * x 2 ^ 2 - 32 * x 3 ^ 2) * w 1
      + (-32 * x 0 * x 3 + 64 * x 1 * x 2 + 72 * x 2 ^ 2 * x 3 - 24 * x 3 ^ 3) * w 2
      + (-32 * x 0 * x 2 - 64 * x 1 * x 3 + 24 * x 2 ^ 3 - 72 * x 2 * x 3 ^ 2) * w 3 = 0) := by
  have e (i : Fin 4) : HasFDerivAt (fun y : Fin 4 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x := hasFDerivAt_apply i x
  have hu := ((e 0).add ((e 2).mul (e 2))).sub ((e 3).mul (e 3))
  have hR := hu.const_add 3
  have h0 := (((e 0).mul (e 2)).add ((e 1).mul (e 3))).const_mul 2
  have h1 := (((e 1).mul (e 2)).sub ((e 0).mul (e 3))).const_mul 2
  have h2 := ((((e 0).mul (e 0)).add ((e 1).mul (e 1))).sub ((e 2).mul (e 2))).sub
    ((e 3).mul (e 3))
  have hv := (((e 0).mul (((e 1).const_mul 6).sub (((e 2).mul (e 3)).const_mul 32))).add
    ((e 1).mul ((((e 2).mul (e 2)).sub ((e 3).mul (e 3))).const_mul 32))).add
    ((((e 2).mul (e 3)).mul (((e 2).mul (e 2)).sub ((e 3).mul (e 3)))).const_mul 24)
  have G0 := hR.mul h0
  have G1 := hR.mul h1
  have G2 := hR.mul h2
  have k0 := G0.unique (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
    0).hasFDerivAt).comp x hF.hasFDerivAt)
  have k1 := G1.unique (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
    1).hasFDerivAt).comp x hF.hasFDerivAt)
  have k2 := G2.unique (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
    2).hasFDerivAt).comp x hF.hasFDerivAt)
  have k3 := hv.unique (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ)
    3).hasFDerivAt).comp x hF.hasFDerivAt)
  have q0 := congrArg (fun L => L w) k0
  have q1 := congrArg (fun L => L w) k1
  have q2 := congrArg (fun L => L w) k2
  have q3 := congrArg (fun L => L w) k3
  simp only [ContinuousLinearMap.comp_apply, hw, add_apply,
    sub_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.zero_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply] at q0 q1 q2 q3
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination q0
  · linear_combination q1
  · linear_combination q2
  · linear_combination q3

end OMA.P_mo_24748

theorem OMA.solution : type_of% @OMA.S_mo_24748.main := by
  have hC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) OMA.P_mo_24748.F := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · show ContDiff ℝ _ (fun y : Fin 4 → ℝ =>
        (3 + (y 0 + y 2 * y 2 - y 3 * y 3)) * (2 * (y 0 * y 2 + y 1 * y 3)))
      fun_prop
    · show ContDiff ℝ _ (fun y : Fin 4 → ℝ =>
        (3 + (y 0 + y 2 * y 2 - y 3 * y 3)) * (2 * (y 1 * y 2 - y 0 * y 3)))
      fun_prop
    · show ContDiff ℝ _ (fun y : Fin 4 → ℝ =>
        (3 + (y 0 + y 2 * y 2 - y 3 * y 3)) * (y 0 * y 0 + y 1 * y 1 - y 2 * y 2 - y 3 * y 3))
      fun_prop
    · show ContDiff ℝ _ (fun y : Fin 4 → ℝ =>
        y 0 * (6 * y 1 - 32 * (y 2 * y 3)) + y 1 * (32 * (y 2 * y 2 - y 3 * y 3))
          + 24 * ((y 2 * y 3) * (y 2 * y 2 - y 3 * y 3)))
      fun_prop
  refine ⟨OMA.P_mo_24748.F, hC, ?_⟩
  intro x hs
  have hR : 0 < 3 + (x 0 + x 2 * x 2 - x 3 * x 3) := by
    nlinarith [sq_nonneg (2 * x 0 + 1), sq_nonneg (x 1), sq_nonneg (x 2)]
  have hh : (2 * (x 0 * x 2 + x 1 * x 3)) ^ 2 + (2 * (x 1 * x 2 - x 0 * x 3)) ^ 2
      + (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 - x 3 * x 3) ^ 2 = 1 := by
    linear_combination (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 1) * hs
  have d0 : OMA.P_mo_24748.F x 0
      = (3 + (x 0 + x 2 * x 2 - x 3 * x 3)) * (2 * (x 0 * x 2 + x 1 * x 3)) := rfl
  have d1 : OMA.P_mo_24748.F x 1
      = (3 + (x 0 + x 2 * x 2 - x 3 * x 3)) * (2 * (x 1 * x 2 - x 0 * x 3)) := rfl
  have d2 : OMA.P_mo_24748.F x 2
      = (3 + (x 0 + x 2 * x 2 - x 3 * x 3))
        * (x 0 * x 0 + x 1 * x 1 - x 2 * x 2 - x 3 * x 3) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a0, a1, a2⟩
    rw [d0] at a0
    rw [d1] at a1
    rw [d2] at a2
    have b0 := (mul_eq_zero.mp a0).resolve_left hR.ne.symm
    have b1 := (mul_eq_zero.mp a1).resolve_left hR.ne.symm
    have b2 := (mul_eq_zero.mp a2).resolve_left hR.ne.symm
    rw [b0, b1, b2] at hh
    norm_num at hh
  · intro w ht hw
    have hF : DifferentiableAt ℝ OMA.P_mo_24748.F x := (hC.differentiable (by simp)) x
    obtain ⟨E0, E1, E2, E3⟩ := OMA.P_mo_24748.derivs x w hw hF
    obtain ⟨p0, p1, p2, p3⟩ := OMA.P_mo_24748.alg (x 0) (x 1) (x 2) (x 3) (w 0) (w 1) (w 2)
      (w 3) hs ht E0 E1 E2 E3
    funext i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact p3
  · have hsq : Real.sqrt (OMA.P_mo_24748.F x 0 ^ 2 + OMA.P_mo_24748.F x 1 ^ 2
        + OMA.P_mo_24748.F x 2 ^ 2) = 3 + (x 0 + x 2 * x 2 - x 3 * x 3) := by
      have e : OMA.P_mo_24748.F x 0 ^ 2 + OMA.P_mo_24748.F x 1 ^ 2
          + OMA.P_mo_24748.F x 2 ^ 2 = (3 + (x 0 + x 2 * x 2 - x 3 * x 3)) ^ 2 := by
        rw [d0, d1, d2]
        linear_combination (3 + (x 0 + x 2 * x 2 - x 3 * x 3)) ^ 2 * hh
      rw [e]
      exact Real.sqrt_sq hR.le
    unfold OMA.S_mo_24748.retr OMA.S_mo_24748.hopf
    rw [hsq, d0, d1, d2, mul_div_cancel_left₀ _ hR.ne.symm, mul_div_cancel_left₀ _ hR.ne.symm,
      mul_div_cancel_left₀ _ hR.ne.symm]
    congr 3
    ring
