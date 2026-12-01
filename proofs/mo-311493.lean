import OMAStatements.S_mo_311493
import Mathlib

open OMA.S_mo_311493
open scoped TensorProduct

namespace OMA.P_mo_311493

noncomputable section

private abbrev V2 := Fin 2 → ℂ

private def e0 : V2 := ![1, 0]
private def e1 : V2 := ![0, 1]

private def shearMap : V2 ≃ₗ[ℂ] V2 where
  toFun x := ![-x 0 + x 1, -x 1]
  invFun x := ![-x 0 - x 1, -x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp

private lemma shearMap_e0 : shearMap e0 = -e0 := by
  ext i
  fin_cases i <;> simp [shearMap, e0]

private lemma shearMap_e1 : shearMap e1 = e0 - e1 := by
  ext i
  fin_cases i <;> simp [shearMap, e0, e1]

private def counterBraiding : (V2 ⊗[ℂ] V2) ≃ₗ[ℂ] (V2 ⊗[ℂ] V2) :=
  TensorProduct.comm ℂ V2 V2 ≪≫ₗ TensorProduct.congr shearMap (LinearEquiv.refl ℂ V2)

private lemma counterBraiding_tmul (x y : V2) :
    counterBraiding (x ⊗ₜ[ℂ] y) = shearMap y ⊗ₜ[ℂ] x := by
  simp [counterBraiding]

private lemma counterBraiding_isBraiding : IsBraiding counterBraiding := by
  unfold IsBraiding
  refine TensorProduct.ext' fun xy z => ?_
  refine TensorProduct.induction_on xy ?_ ?_ ?_
  · simp
  · intro x y
    simp [counterBraiding_tmul]
  · intro a b ha hb
    simp [TensorProduct.add_tmul, map_add, ha, hb]

private lemma braidGen_two_tmul (x y : V2) (a : ℂ) :
    braidGen counterBraiding 2 ⟨0, by omega⟩ (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] a)) =
      shearMap y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] a) := by
  change ((TensorProduct.assoc ℂ V2 V2 ℂ).toLinearMap ∘ₗ
    TensorProduct.map counterBraiding.toLinearMap LinearMap.id ∘ₗ
    (TensorProduct.assoc ℂ V2 V2 ℂ).symm.toLinearMap) (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] a)) =
      shearMap y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] a)
  simp [counterBraiding_tmul]

private lemma matsumotoLift_two_one :
    matsumotoLift counterBraiding 2 (1 : Equiv.Perm (Fin 2)) = 1 := by
  have h1 : ∃ w, isReducedWord 2 (1 : Equiv.Perm (Fin 2)) w :=
    ⟨[], rfl, fun _ _ => Nat.zero_le _⟩
  unfold matsumotoLift
  rw [dif_pos h1]
  have hlen : (Classical.choose h1).length ≤ 0 :=
    (Classical.choose_spec h1).2 [] rfl
  have hw : Classical.choose h1 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  rw [hw]
  rfl

private lemma matsumotoLift_two_swap :
    matsumotoLift counterBraiding 2 (Equiv.swap (0 : Fin 2) 1) =
      braidGen counterBraiding 2 ⟨0, by omega⟩ := by
  have hswap_ne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  have hword : wordPerm 2 [⟨0, by omega⟩] = Equiv.swap (0 : Fin 2) 1 := by
    simp [wordPerm, adjSwap]
  have h2 : ∃ w, isReducedWord 2 (Equiv.swap (0 : Fin 2) 1) w := by
    refine ⟨[⟨0, by omega⟩], hword, ?_⟩
    intro w' hw'
    cases w' with
    | nil => exact absurd hw'.symm hswap_ne
    | cons _ _ => simp
  unfold matsumotoLift
  rw [dif_pos h2]
  have hspec := Classical.choose_spec h2
  have hlen : (Classical.choose h2).length ≤ 1 := hspec.2 [⟨0, by omega⟩] hword
  cases hw : Classical.choose h2 with
  | nil =>
      have : wordPerm 2 [] = Equiv.swap (0 : Fin 2) 1 := hw ▸ hspec.1
      exact absurd this.symm hswap_ne
  | cons a rest =>
      rw [hw] at hlen
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      have ha : a = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hrest
      rw [ha]
      simp [wordAct]

private lemma perm_fin2_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap (0 : Fin 2) 1} := by
  decide

private lemma quantumSymmetrizer_two_eq :
    quantumSymmetrizer counterBraiding 2 =
      ((2 : ℂ)⁻¹) • (1 + braidGen counterBraiding 2 ⟨0, by omega⟩) := by
  unfold quantumSymmetrizer
  rw [perm_fin2_univ, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  rw [matsumotoLift_two_one, matsumotoLift_two_swap]
  norm_num

private def witnessVec : V2 ⊗[ℂ] (V2 ⊗[ℂ] ℂ) :=
  e0 ⊗ₜ[ℂ] (e1 ⊗ₜ[ℂ] (1 : ℂ)) + e1 ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] (1 : ℂ))

private def braidGen2 : Module.End ℂ (V2 ⊗[ℂ] (V2 ⊗[ℂ] ℂ)) :=
  braidGen counterBraiding 2 ⟨0, by omega⟩

private lemma braidGen2_tmul (x y : V2) (a : ℂ) :
    braidGen2 (x ⊗ₜ[ℂ] (y ⊗ₜ[ℂ] a)) = shearMap y ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] a) :=
  braidGen_two_tmul x y a

private lemma quantumSymmetrizer_two_apply (x : V2 ⊗[ℂ] (V2 ⊗[ℂ] ℂ)) :
    quantumSymmetrizer counterBraiding 2 x = ((2 : ℂ)⁻¹) • (x + braidGen2 x) := by
  rw [quantumSymmetrizer_two_eq]
  rfl

private lemma quantumSymmetrizer_two_witness :
    quantumSymmetrizer counterBraiding 2 witnessVec =
      ((2 : ℂ)⁻¹) • (e0 ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] (1 : ℂ))) := by
  rw [quantumSymmetrizer_two_apply]
  have hbraid :
      braidGen2 witnessVec =
        (e0 ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] (1 : ℂ)) - e1 ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] (1 : ℂ))) +
          -(e0 ⊗ₜ[ℂ] (e1 ⊗ₜ[ℂ] (1 : ℂ))) := by
    dsimp [witnessVec]
    rw [map_add, braidGen2_tmul, braidGen2_tmul, shearMap_e1, shearMap_e0,
      TensorProduct.sub_tmul, TensorProduct.neg_tmul]
  rw [hbraid]
  congr 1
  dsimp [witnessVec]
  abel

private lemma quantumSymmetrizer_two_sq_witness :
    (quantumSymmetrizer counterBraiding 2 ∘ₗ quantumSymmetrizer counterBraiding 2) witnessVec = 0 := by
  change quantumSymmetrizer counterBraiding 2 (quantumSymmetrizer counterBraiding 2 witnessVec) = 0
  rw [quantumSymmetrizer_two_witness, quantumSymmetrizer_two_apply]
  have hbraid :
      braidGen2 (((2 : ℂ)⁻¹) • (e0 ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] (1 : ℂ)))) =
        -(((2 : ℂ)⁻¹) • (e0 ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] (1 : ℂ)))) := by
    rw [map_smul, braidGen2_tmul, shearMap_e0, TensorProduct.neg_tmul, smul_neg]
  rw [hbraid, add_neg_cancel, smul_zero]
  rfl

private lemma witness_image_ne_zero :
    quantumSymmetrizer counterBraiding 2 witnessVec ≠ 0 := by
  rw [quantumSymmetrizer_two_witness]
  intro h
  let proj0 : V2 →ₗ[ℂ] ℂ := LinearMap.proj 0
  let φ : V2 ⊗[ℂ] (V2 ⊗[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
      TensorProduct.map proj0 ((TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ
        TensorProduct.map proj0 LinearMap.id)
  have hφ : φ (((2 : ℂ)⁻¹) • (e0 ⊗ₜ[ℂ] (e0 ⊗ₜ[ℂ] (1 : ℂ)))) = φ 0 := congrArg φ h
  rw [map_zero] at hφ
  simp [φ, proj0, e0] at hφ

end

end OMA.P_mo_311493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311493.main) := by
  intro h
  have hker :=
    h OMA.P_mo_311493.V2 OMA.P_mo_311493.counterBraiding
      OMA.P_mo_311493.counterBraiding_isBraiding 2 (by omega)
  have hmem_sq :
      OMA.P_mo_311493.witnessVec ∈
        LinearMap.ker
          (quantumSymmetrizer OMA.P_mo_311493.counterBraiding 2 ∘ₗ
            quantumSymmetrizer OMA.P_mo_311493.counterBraiding 2) :=
    OMA.P_mo_311493.quantumSymmetrizer_two_sq_witness
  rw [← hker] at hmem_sq
  exact OMA.P_mo_311493.witness_image_ne_zero hmem_sq
