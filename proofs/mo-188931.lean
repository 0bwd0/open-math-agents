import OMAStatements.S_mo_188931

namespace OMA.P_mo_188931

open MeasureTheory UnitAddTorus Complex

/-- The constant multi-index `k` on the one-dimensional torus. -/
def cst (k : ℤ) : Fin 1 → ℤ := fun _ => k

/-- The trigonometric polynomial `1 + a e(x) + e(2x)` on the one-dimensional torus, in `L²`. -/
noncomputable def F (a : ℂ) : Lp ℂ 2 (OMA.S_mo_188931.haar 1) :=
  mFourierLp 2 (cst 0) + a • mFourierLp 2 (cst 1) + mFourierLp 2 (cst 2)

theorem ip (p q : Fin 1 → ℤ) :
    inner ℂ (mFourierLp 2 p) (mFourierLp 2 q) = if p = q then (1 : ℂ) else 0 :=
  orthonormal_iff_ite.mp orthonormal_mFourier p q

theorem coeff (a : ℂ) (p : Fin 1 → ℤ) :
    mFourierCoeff (F a) p =
      (if p = cst 0 then (1 : ℂ) else 0) + a * (if p = cst 1 then (1 : ℂ) else 0)
        + (if p = cst 2 then (1 : ℂ) else 0) := by
  refine (mFourierBasis_repr (F a) p).symm.trans ?_
  rw [HilbertBasis.repr_apply_apply, coe_mFourierBasis, F,
    inner_add_right, inner_add_right, inner_smul_right, ip, ip, ip]

theorem hcst (p : Fin 1 → ℤ) (k : ℤ) : (p = cst k) ↔ p 0 = k := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; funext i; rw [Fin.fin_one_eq_zero i]; exact h

theorem coeff_norm (p : Fin 1 → ℤ) :
    ‖mFourierCoeff (F I) p‖ = ‖mFourierCoeff (F (-I)) p‖ := by
  rw [coeff, coeff]
  simp only [hcst]
  by_cases h0 : p 0 = 0
  · simp [h0]
  · by_cases h1 : p 0 = 1
    · simp [h1]
    · simp [h0, h1]

theorem alg (z : ℂ) (hz : z * (starRingEnd ℂ) z = 1) :
    ‖1 + I * z + z * z‖ = ‖1 + -I * z + z * z‖ := by
  have h : z.re * z.re + z.im * z.im = 1 := by
    have := congrArg Complex.re hz
    simpa using this
  have h2 : Complex.normSq (1 + I * z + z * z) = Complex.normSq (1 + -I * z + z * z) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im]
    linear_combination (4 * z.im) * h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

theorem pointwise (a : ℂ) : ∀ᵐ x ∂(OMA.S_mo_188931.haar 1), F a x
    = 1 + a * mFourier (cst 1) x + mFourier (cst 1) x * mFourier (cst 1) x := by
  have h0 : mFourier (cst 0) = 1 := mFourier_zero
  have h2 : ∀ x, mFourier (cst 2) x = mFourier (cst 1) x * mFourier (cst 1) x := by
    intro x; rw [← mFourier_add]; rfl
  have A := Lp.coeFn_add (mFourierLp 2 (cst 0) + a • mFourierLp 2 (cst 1)) (mFourierLp 2 (cst 2))
  have B := Lp.coeFn_add (mFourierLp 2 (cst 0)) (a • mFourierLp 2 (cst 1))
  have C := Lp.coeFn_smul a (mFourierLp 2 (cst 1))
  filter_upwards [A, B, C, coeFn_mFourierLp 2 (cst 0), coeFn_mFourierLp 2 (cst 1),
    coeFn_mFourierLp 2 (cst 2)] with x hA hB hC h0' h1' h2'
  rw [F, hA, Pi.add_apply, hB, Pi.add_apply, hC, Pi.smul_apply, h0', h1', h2', h0, h2]
  rfl

theorem hz (x : UnitAddTorus (Fin 1)) :
    mFourier (cst 1) x * (starRingEnd ℂ) (mFourier (cst 1) x) = 1 := by
  rw [← mFourier_neg, ← mFourier_add, add_neg_cancel, mFourier_zero]; rfl

theorem not_prop (c : ℂ) : F (-I) ≠ c • F I := by
  intro hc
  have e0 := congrArg (inner ℂ (mFourierLp 2 (cst 0))) hc
  have e1 := congrArg (inner ℂ (mFourierLp 2 (cst 1))) hc
  simp only [F, inner_add_right, inner_smul_right, ip, hcst] at e0 e1
  simp [cst] at e0 e1
  rw [← e0] at e1
  have h := congrArg Complex.im e1
  norm_num at h

end OMA.P_mo_188931

open MeasureTheory UnitAddTorus Complex OMA.P_mo_188931 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188931.main) := by
  intro H
  obtain ⟨c, -, hc⟩ := H 1 (F I) (F (-I)) (by
    filter_upwards [pointwise I, pointwise (-I)] with x h1 h2
    rw [h1, h2]; exact alg _ (hz x)) coeff_norm
  exact not_prop c hc
