import OMAStatements.S_mo_303241
import Mathlib

open OMA.S_mo_303241

noncomputable section

private def dx : Base →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
private def dy : Base →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
private def dz : Base →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private def A (p : Base) : Base →L[ℝ] ℝ := dz - p.1 • dy

private theorem a_smooth : ContDiff ℝ ⊤ A := by
  unfold A
  fun_prop

private theorem a_x (p : Base) : A p X = 0 := by simp [A, X, dy, dz]
private theorem a_y (p : Base) : A p (Y p) = 0 := by simp [A, Y, dy, dz]

private theorem a_horizontal (p v : Base) (hv : v ∈ Horizontal p) : A p v = 0 := by
  refine (Submodule.span_le.mpr ?_ : Horizontal p ≤ (A p).ker) hv
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact a_x p
  · exact a_y p

private theorem da (p : Base) : HasFDerivAt A (dx.smulRight (-dy)) p := by
  unfold A
  convert (hasFDerivAt_const (c := dz) (x := p)).sub (dx.hasFDerivAt.smul_const dy) using 1 <;> ext v w <;> simp [dx]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303241.main) := by
  intro h
  have frames : ∀ p, LocalFrame A p := by
    intro p
    refine ⟨Set.univ, fun _ => 1, isOpen_univ, Set.mem_univ _, contDiff_const.contDiffOn, ?_⟩
    intro q _
    refine ⟨one_ne_zero, ?_⟩
    intro v hv
    simp [CovDeriv, a_horizontal q v hv]
  have hcurv := (h A a_smooth).2 frames (0 : Base) X (Y 0)
    (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
  norm_num [Curvature, (da _).fderiv, dx, dy, X, Y] at hcurv
