import OMAStatements.S_mo_219315
import Mathlib
open Polynomial
 theorem OMA.solution : type_of% @OMA.S_mo_219315.main := by
  classical
  intro k n hk hn w hw
  have K : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let a (i : Fin k) : ℝ := ((i:ℕ) + (1/2:ℝ)) * Real.pi / k
  have ha (i : Fin k) : 0 ≤ a i ∧ a i < Real.pi := by
    have hi : ((i:ℕ):ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    constructor
    · dsimp [a]; positivity
    · apply (div_lt_iff₀ K).2
      nlinarith [mul_pos (show 0 < (k:ℝ) - ((i:ℕ) + (1/2:ℝ)) by linarith) Real.pi_pos]
  have hp (i : Fin k) : 0 < Real.cos (a i) + 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (ha i).1 le_rfl (ha i).2
    rw [Real.cos_pi] at this; linarith
  let r (i : Fin k) := (Real.cos (a i) + 1) ^ ((n:ℝ)⁻¹)
  let z (i : Fin k) := (r i : ℂ) * w
  have hr (i : Fin k) : r i ^ n = Real.cos (a i) + 1 := Real.rpow_inv_natCast_pow (hp i).le (by omega)
  have hz (i : Fin k) : z i ^ n - 1 = (Real.cos (a i) : ℂ) := by
    dsimp only [z]; rw [mul_pow, hw, mul_one, ← Complex.ofReal_pow, hr]; push_cast; ring
  refine ⟨Finset.univ.image z, ?_, ?_⟩
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h
    have hc := (hz i).symm.trans ((congrArg (fun t : ℂ => t^n-1) h).trans (hz j))
    have he := Real.strictAntiOn_cos.injOn (show a i ∈ Set.Icc 0 Real.pi from ⟨(ha i).1,(ha i).2.le⟩) (show a j ∈ Set.Icc 0 Real.pi from ⟨(ha j).1,(ha j).2.le⟩) (Complex.ofReal_injective hc)
    apply Fin.ext
    dsimp [a] at he
    have he' := (div_left_inj' K.ne').mp he
    have he'' := (mul_left_inj' Real.pi_pos.ne').mp he'
    exact_mod_cast (add_left_inj _).mp he''
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨?_, r i, Real.rpow_pos_of_pos (hp i) _, rfl⟩
    rw [eval_comp]; simp only [eval_sub, eval_pow, eval_X, eval_one, hz, Complex.ofReal_cos, Chebyshev.T_complex_cos]
    norm_cast
    have he : (k:ℝ) * a i = Real.pi / 2 + (i:ℕ) * Real.pi := by dsimp [a]; field_simp; ring
    rw [he, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
