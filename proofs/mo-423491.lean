import OMAStatements.S_mo_423491
import Mathlib

open scoped TensorProduct

private def counterBilin :
    (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x :=
    { toFun := fun v => ![x 0 * v 0 + x 1 * v 1, x 1 * v 0 + x 2 * v 1]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  map_add' x y := by
    ext v i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext v i
    fin_cases i <;> simp <;> ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423491.main) := by
  intro hmain
  let L : ((Fin 3 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] (Fin 2 → ℂ) :=
    TensorProduct.lift counterBilin
  let W : Submodule ℂ ((Fin 3 → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) := LinearMap.ker L
  have hrange : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro y _
    refine ⟨y 0 • (Pi.single 0 1 ⊗ₜ[ℂ] Pi.single 0 1) +
      y 1 • (Pi.single 2 1 ⊗ₜ[ℂ] Pi.single 1 1), ?_⟩
    ext i
    fin_cases i <;> simp [L, TensorProduct.lift.tmul, counterBilin]
  have hdim : Module.finrank ℂ W = (3 - 1) * (2 - 1) + 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hrange, finrank_top, Module.finrank_tensorProduct] at hrn
    simp only [Module.finrank_fin_fun] at hrn
    dsimp only [W]
    omega
  obtain ⟨H, v, hv, hHdim, hHW⟩ :=
    hmain 3 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) W hdim
  have hv_cases : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2]
  have hker : ∀ h ∈ H, h 0 * v 0 + h 1 * v 1 = 0 ∧ h 1 * v 0 + h 2 * v 1 = 0 := by
    intro h hh
    have hL : L (h ⊗ₜ[ℂ] v) = 0 := LinearMap.mem_ker.mp (hHW h hh)
    have h0 := congrArg (fun f => f 0) hL
    have h1 := congrArg (fun f => f 1) hL
    simp only [L, TensorProduct.lift.tmul, counterBilin, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.zero_apply] at h0 h1
    exact ⟨h0, h1⟩
  rcases hv_cases with hv0 | hv1
  · let proj : H →ₗ[ℂ] ℂ :=
      { toFun := fun h => h.1 2
        map_add' := fun a b => rfl
        map_smul' := fun c a => rfl }
    have hinj : Function.Injective proj := by
      intro a b hab
      ext i
      have ha := hker a.1 a.2
      have hb := hker b.1 b.2
      have h2 : a.1 2 = b.1 2 := hab
      have h1 : a.1 1 = b.1 1 := by
        apply mul_right_cancel₀ hv0
        linear_combination ha.2 - hb.2 - v 1 * h2
      have h0 : a.1 0 = b.1 0 := by
        apply mul_right_cancel₀ hv0
        linear_combination ha.1 - hb.1 - v 1 * h1
      fin_cases i <;> assumption
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_self, hHdim] at hle
    omega
  · let proj : H →ₗ[ℂ] ℂ :=
      { toFun := fun h => h.1 0
        map_add' := fun a b => rfl
        map_smul' := fun c a => rfl }
    have hinj : Function.Injective proj := by
      intro a b hab
      ext i
      have ha := hker a.1 a.2
      have hb := hker b.1 b.2
      have h0 : a.1 0 = b.1 0 := hab
      have h1 : a.1 1 = b.1 1 := by
        apply mul_right_cancel₀ hv1
        linear_combination ha.1 - hb.1 - v 0 * h0
      have h2 : a.1 2 = b.1 2 := by
        apply mul_right_cancel₀ hv1
        linear_combination ha.2 - hb.2 - v 0 * h1
      fin_cases i <;> assumption
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_self, hHdim] at hle
    omega
