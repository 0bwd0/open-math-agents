import OMAStatements.S_mo_300871
import Mathlib

open scoped Matrix.Norms.Elementwise in
theorem OMA.solution : type_of% @OMA.S_mo_300871.main := by
  intro n m hnm E hE
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' E)
    (LinearMap.ker_eq_bot.2 hE)
  set F0 : Matrix (Fin n) (Fin m) ℝ := LinearMap.toMatrix' L with hF0
  have hF0E : F0 * E = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, hF0, Matrix.toLin'_toMatrix', hL, Matrix.toLin'_one]
  let Φ : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun G => G * E
      map_add' := fun a b => Matrix.add_mul a b E
      map_smul' := fun c a => Matrix.smul_mul c a E }
  have hΦ : Function.Surjective Φ := by
    intro H
    refine ⟨H * F0, ?_⟩
    show H * F0 * E = H
    rw [Matrix.mul_assoc, hF0E, Matrix.mul_one]
  set W := LinearMap.ker Φ with hW
  have hrank := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 hΦ, finrank_top, Module.finrank_matrix,
    Module.finrank_matrix] at hrank
  simp only [Module.finrank_self, Fintype.card_fin, mul_one] at hrank
  have hrank' : n * n + Module.finrank ℝ W = n * m := hrank
  have hWr : Module.finrank ℝ W = Module.finrank ℝ (Fin (n * (m - n)) → ℝ) := by
    rw [Module.finrank_fin_fun, Nat.mul_sub]
    have : n * n ≤ n * m := Nat.mul_le_mul_left n hnm
    omega
  let e : (Fin (n * (m - n)) → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ hWr.symm
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  let π := Submodule.projectionOnto W C hC
  let P : (Fin (n * (m - n)) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ := W.subtype ∘ₗ e.toLinearMap
  let Q : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] (Fin (n * (m - n)) → ℝ) := e.symm.toLinearMap ∘ₗ π
  have hQP : ∀ x, Q (P x) = x := by
    intro x
    simp only [P, Q, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
    simp only [π]
    rw [Submodule.projectionOnto_apply_left]
    simp
  refine ⟨fun x => F0 + P x, fun F => Q (F - F0), ?_, ?_, ?_, ?_⟩
  · ext F
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩
      have hPx : P x ∈ W := (e x).2
      have h1 : (F0 + P x) * E = 1 := by
        rw [Matrix.add_mul]
        have : P x * E = 0 := hPx
        rw [this, add_zero, hF0E]
      refine ⟨h1, ?_⟩
      intro v w hvw
      have h2 : ∀ u, (Matrix.toLin' E.transpose) (Matrix.toLin' (F0 + P x).transpose u) = u := by
        intro u
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Matrix.transpose_mul, h1,
          Matrix.transpose_one, Matrix.toLin'_one, LinearMap.id_apply]
      rw [← h2 v, ← h2 w, hvw]
    · rintro ⟨h1, -⟩
      have hm : F - F0 ∈ W := by
        show (F - F0) * E = 0
        rw [Matrix.sub_mul, h1, hF0E, sub_self]
      refine ⟨e.symm ⟨F - F0, hm⟩, ?_⟩
      simp only [P, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
        Submodule.subtype_apply]
      abel
  · intro x
    simp only [add_sub_cancel_left]
    exact hQP x
  · have : (fun x => F0 + P x) = fun x => F0 + (LinearMap.toContinuousLinearMap P) x := rfl
    rw [this]
    exact contDiff_const.add (ContinuousLinearMap.contDiff _)
  · have : (fun F => Q (F - F0)) = fun F => (LinearMap.toContinuousLinearMap Q) (F - F0) := rfl
    rw [this]
    exact (ContinuousLinearMap.contDiff _).comp (contDiff_id.sub contDiff_const)
