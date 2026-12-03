import OMAStatements.S_mo_319946
import Mathlib

namespace OMA.P_mo_319946

open OMA.S_mo_319946

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

private lemma norm_fin1 (v : E1) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma inner_fin1 (x y : E1) : inner ℝ x y = x 0 * y 0 := by
  simp [PiLp.inner_apply, mul_comm]

private noncomputable def f1 (x : E1) : ℝ := (1 / 2) * (x 0) ^ 2

private noncomputable def f2 (x : E1) : ℝ := (1 / 2) * (x 0) ^ 2 + x 0

private lemma f1_unifConvex : IsUniformlyConvex 2 1 f1 := by
  intro x x' α _
  have hnorm : ‖x - x'‖ ^ (2 : ℝ) = (x 0 - x' 0) ^ 2 := by
    rw [Real.rpow_two, norm_fin1]
    simp [sq_abs]
  rw [hnorm]
  simp only [f1, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

private lemma f2_unifConvex : IsUniformlyConvex 2 1 f2 := by
  intro x x' α _
  have hnorm : ‖x - x'‖ ^ (2 : ℝ) = (x 0 - x' 0) ^ 2 := by
    rw [Real.rpow_two, norm_fin1]
    simp [sq_abs]
  rw [hnorm]
  simp only [f2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

private lemma f1_f2_close (x : E1) : |f1 x - f2 x| ≤ 1 * ‖x‖ := by
  rw [one_mul, norm_fin1]
  simp [f1, f2]

private lemma fenchel_f1 (y : E1) : fenchelConjugate f1 y = (1 / 2) * (y 0) ^ 2 := by
  unfold fenchelConjugate
  apply IsGreatest.csSup_eq
  refine ⟨⟨y, ?_⟩, ?_⟩
  · dsimp only
    rw [inner_fin1]
    simp only [f1]
    ring
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [inner_fin1]
    simp only [f1]
    nlinarith [sq_nonneg (x 0 - y 0)]

private lemma fenchel_f2 (y : E1) : fenchelConjugate f2 y = (1 / 2) * (y 0 - 1) ^ 2 := by
  unfold fenchelConjugate
  apply IsGreatest.csSup_eq
  refine ⟨⟨WithLp.toLp 2 (fun _ : Fin 1 => y 0 - 1), ?_⟩, ?_⟩
  · dsimp only
    rw [inner_fin1]
    simp only [f2]
    ring
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [inner_fin1]
    simp only [f2]
    nlinarith [sq_nonneg (x 0 - (y 0 - 1))]

private lemma hasGradientAt_quad (a : ℝ) :
    HasGradientAt (fun y : E1 => (1 / 2) * (y 0 - a) ^ 2)
      (WithLp.toLp 2 (fun _ : Fin 1 => -a)) 0 := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let p : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hφ : HasDerivAt (fun t : ℝ => (1 / 2) * (t - a) ^ 2) (-a) (p 0) := by
    rw [map_zero]
    have h1 : HasDerivAt (fun t : ℝ => t - a) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).sub_const a
    have h2 : HasDerivAt (fun t : ℝ => (t - a) ^ 2) (2 * (0 - a) ^ (2 - 1) * 1) (0 : ℝ) :=
      h1.pow 2
    have h3 := h2.const_mul (1 / 2 : ℝ)
    have heq : (1 / 2 : ℝ) * (2 * (0 - a) ^ (2 - 1) * 1) = -a := by
      simp only [Nat.reduceSub, pow_one]
      ring
    rwa [heq] at h3
  have hcomp : HasFDerivAt (fun y : E1 => (1 / 2) * (y 0 - a) ^ 2) ((-a) • p) 0 :=
    hφ.comp_hasFDerivAt 0 p.hasFDerivAt
  have hEq :
      (InnerProductSpace.toDual ℝ E1) (WithLp.toLp 2 (fun _ : Fin 1 => -a)) = (-a) • p := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_fin1]
    simp [p]
  rw [hEq]
  exact hcomp

private lemma grad_fenchel_f1_zero : gradient (fenchelConjugate f1) 0 = 0 := by
  have hfn : fenchelConjugate f1 = fun y : E1 => (1 / 2) * (y 0 - 0) ^ 2 := by
    ext y
    rw [fenchel_f1]
    ring
  rw [hfn, (hasGradientAt_quad 0).gradient]
  ext i
  simp

private lemma grad_fenchel_f2_zero :
    gradient (fenchelConjugate f2) 0 = WithLp.toLp 2 (fun _ : Fin 1 => (-1 : ℝ)) := by
  have hfn : fenchelConjugate f2 = fun y : E1 => (1 / 2) * (y 0 - 1) ^ 2 := by
    ext y
    exact fenchel_f2 y
  rw [hfn, (hasGradientAt_quad 1).gradient]

end OMA.P_mo_319946

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  obtain ⟨c, _, hbound⟩ := h 1 2 1 (le_refl 2) zero_lt_one
  have hineq := hbound OMA.P_mo_319946.f1 OMA.P_mo_319946.f2 1
    OMA.P_mo_319946.f1_unifConvex OMA.P_mo_319946.f2_unifConvex
    zero_lt_one OMA.P_mo_319946.f1_f2_close 0
  rw [OMA.P_mo_319946.grad_fenchel_f1_zero, OMA.P_mo_319946.grad_fenchel_f2_zero] at hineq
  rw [OMA.P_mo_319946.norm_fin1] at hineq
  simp at hineq
  linarith
