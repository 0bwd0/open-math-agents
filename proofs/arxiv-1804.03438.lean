import OMAStatements.S_arxiv_1804_03438
import Mathlib

namespace OMA.W201P5

open scoped InnerProductSpace

theorem adj_bound {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : (H →L[ℂ] H)ˣ) (f : H) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (h : OMA.S_arxiv_1804_03438.HasOrbitFrameBounds T f A B) (n : ℤ) (x : H) :
    Real.sqrt (A / B) * ‖x‖ ≤ ‖(↑(T ^ n) : H →L[ℂ] H).adjoint x‖ := by
  set S : H →L[ℂ] H := (↑(T ^ n) : H →L[ℂ] H)
  set z := S.adjoint x
  have key : ∀ j : ℤ, ‖⟪z, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2 =
      ‖⟪x, (↑(T ^ (n + j)) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2 := by
    intro j
    have h1 : ⟪z, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ = ⟪x, S ((↑(T ^ j) : H →L[ℂ] H) f)⟫_ℂ := by
      simp only [z]
      exact ContinuousLinearMap.adjoint_inner_left S _ x
    rw [h1, zpow_add, Units.val_mul]
    rfl
  obtain ⟨_, hx1, _⟩ := h x
  obtain ⟨_, _, hz2⟩ := h z
  have hsum : (∑' j : ℤ, ‖⟪z, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2) =
      ∑' j : ℤ, ‖⟪x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2 := by
    simp_rw [key]
    exact (Equiv.addLeft n).tsum_eq (fun j => ‖⟪x, (↑(T ^ j) : H →L[ℂ] H) f⟫_ℂ‖ ^ 2)
  have hmain : A * ‖x‖ ^ 2 ≤ B * ‖z‖ ^ 2 := by
    have := hz2; rw [hsum] at this; linarith
  have h2 : A / B * ‖x‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]; linarith
  have h3 : (Real.sqrt (A / B) * ‖x‖) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hA.le hB.le)]; exact h2
  exact (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (norm_nonneg _) (by norm_num)).1 h3

end OMA.W201P5

open scoped InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_03438.main := by
  intro H _ _ _ T f A B hA hB h n x
  refine ⟨?_, OMA.W201P5.adj_bound T f A B hA hB h n x⟩
  set c := Real.sqrt (A / B)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  set S : H →L[ℂ] H := (↑(T ^ n) : H →L[ℂ] H)
  set R : H →L[ℂ] H := (↑(T ^ n)⁻¹ : H →L[ℂ] H)
  have hRS : R * S = 1 := by simp [R, S]
  set w := R.adjoint x
  have hw : c * ‖w‖ ≤ ‖x‖ := by
    have := OMA.W201P5.adj_bound T f A B hA hB h n w
    have e : S.adjoint w = x := by
      simp only [w]
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp]
      have : R.comp S = 1 := hRS
      rw [this, ContinuousLinearMap.adjoint_one]; rfl
    rwa [e] at this
  have hxx : ‖x‖ ^ 2 ≤ ‖S x‖ * ‖w‖ := by
    have e1 : (‖x‖ ^ 2 : ℂ) = ⟪x, x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have e2 : ⟪x, x⟫_ℂ = ⟪S x, w⟫_ℂ := by
      simp only [w]
      rw [ContinuousLinearMap.adjoint_inner_right]
      congr 1
      rw [← ContinuousLinearMap.mul_apply, hRS]; rfl
    have : ‖x‖ ^ 2 = ‖⟪S x, w⟫_ℂ‖ := by
      rw [← e2, ← e1]; norm_cast; simp
    rw [this]; exact norm_inner_le_norm _ _
  rcases (norm_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have : c * ‖x‖ ^ 2 ≤ ‖S x‖ * ‖x‖ := by
      calc c * ‖x‖ ^ 2 ≤ c * (‖S x‖ * ‖w‖) := mul_le_mul_of_nonneg_left hxx hc
        _ = ‖S x‖ * (c * ‖w‖) := by ring
        _ ≤ ‖S x‖ * ‖x‖ := mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    nlinarith
