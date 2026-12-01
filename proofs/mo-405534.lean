import OMAStatements.S_mo_405534
import Mathlib
open OMA.S_mo_405534
theorem OMA.solution : type_of% @OMA.S_mo_405534.main := by
  let e : ℝ ≃+ ℝ :=
    { toFun := fun x => x / 2, invFun := fun x => x * 2,
      left_inv := by intro x; ring,
      right_inv := by intro x; ring,
      map_add' := by intro x y; ring }
  let f : ℝ ≃ₜ+ ℝ := ContinuousAddEquiv.mk e (continuous_id.div_const 2) (continuous_id.mul_const 2)
  refine ⟨AddCircle.isCoveringMap_coe _, f, ?_⟩
  rintro ⟨g, hg⟩
  have h := hg 1
  have ho : ((1 : ℝ) : T) = 0 := (AddCircle.coe_eq_zero_iff _).2 ⟨1, by simp⟩
  rw [ho, map_zero] at h
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 h.symm
  change n • (1 : ℝ) = 1 / 2 at hn
  simp only [zsmul_eq_mul, mul_one] at hn
  have hp : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hq : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega
