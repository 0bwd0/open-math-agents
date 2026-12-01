import OMAStatements.S_mo_100857
import Mathlib

open scoped TensorProduct
open OMA.S_mo_100857

section
variable {H : Type} [Ring H] [HopfAlgebra ℂ H]

private theorem assocChar (f g h : H →ₗ[ℂ] ℂ) :
    tensorChar (tensorChar f g) h = tensorChar f (tensorChar g h) := by
  let μ := LinearMap.mul' ℂ ℂ
  let δ : H →ₗ[ℂ] H ⊗[ℂ] H := Coalgebra.comul
  let L := μ ∘ₗ TensorProduct.map (μ ∘ₗ TensorProduct.map f g) h
  let R := μ ∘ₗ TensorProduct.map f (μ ∘ₗ TensorProduct.map g h)
  have eq : L = R ∘ₗ (TensorProduct.assoc ℂ H H H).toLinearMap := by
    apply TensorProduct.ext'
    intro ab c
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [L, R, μ, mul_assoc]
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  have left (a : H) : tensorChar (tensorChar f g) h a = L (LinearMap.rTensor H δ (δ a)) := by
    change (μ ∘ₗ TensorProduct.map (tensorChar f g) h) (δ a) = _
    generalize δ a = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [L, μ, δ, tensorChar, LinearMap.rTensor]
    | add a b ha hb => simp only [map_add, ha, hb]
  have right (a : H) : tensorChar f (tensorChar g h) a = R (LinearMap.lTensor H δ (δ a)) := by
    change (μ ∘ₗ TensorProduct.map f (tensorChar g h)) (δ a) = _
    generalize δ a = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [R, μ, δ, tensorChar, LinearMap.lTensor]
    | add a b ha hb => simp only [map_add, ha, hb]
  ext a
  rw [left, right, eq]
  exact congrArg (fun F : H →ₗ[ℂ] H ⊗[ℂ] (H ⊗[ℂ] H) => R (F a)) Coalgebra.coassoc

private theorem leftUnit (f : H →ₗ[ℂ] ℂ) : tensorChar Coalgebra.counit f = f := by
  ext a
  change (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map Coalgebra.counit f) (Coalgebra.comul a) = f a
  let F := f ∘ₗ (TensorProduct.lid ℂ H).toLinearMap
  have he (z : H ⊗[ℂ] H) :
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map Coalgebra.counit f) z =
        F (LinearMap.rTensor H Coalgebra.counit z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [F, LinearMap.rTensor, smul_eq_mul]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [he]
  have h := congrArg (fun G : H →ₗ[ℂ] ℂ ⊗[ℂ] H => F (G a)) Coalgebra.rTensor_counit_comp_comul
  simpa [F] using h

private theorem rightUnit (f : H →ₗ[ℂ] ℂ) : tensorChar f Coalgebra.counit = f := by
  ext a
  change (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f Coalgebra.counit) (Coalgebra.comul a) = f a
  let F := f ∘ₗ (TensorProduct.rid ℂ H).toLinearMap
  have he (z : H ⊗[ℂ] H) :
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map f Coalgebra.counit) z =
        F (LinearMap.lTensor H Coalgebra.counit z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [F, LinearMap.lTensor, smul_eq_mul, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [he]
  have h := congrArg (fun G : H →ₗ[ℂ] H ⊗[ℂ] ℂ => F (G a)) Coalgebra.lTensor_counit_comp_comul
  simpa [F] using h

private theorem rightInv (x : H →ₐ[ℂ] ℂ) :
    tensorChar x.toLinearMap (x.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) = Coalgebra.counit := by
  ext a
  change (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map x.toLinearMap (x.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ))
      (Coalgebra.comul a) = _
  have he (z : H ⊗[ℂ] H) :
      (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map x.toLinearMap (x.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ)) z =
        (x.toLinearMap ∘ₗ LinearMap.mul' ℂ H ∘ₗ LinearMap.lTensor H (HopfAlgebra.antipode ℂ)) z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [LinearMap.lTensor]
    | add b c hb hc => simp only [map_add, hb, hc]
  rw [he]
  have h := congrArg (fun G : H →ₗ[ℂ] H => x (G a)) (HopfAlgebra.mul_antipode_lTensor_comul (R := ℂ) (A := H))
  simpa using h
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100857.main) := by
  rintro ⟨H, r, h, x, y, _, hyx, hinj⟩
  let g := x.toLinearMap ∘ₗ HopfAlgebra.antipode ℂ
  have hxg : tensorChar x.toLinearMap g = Coalgebra.counit := rightInv x
  have hyg : y.toLinearMap = g := calc
    y.toLinearMap = tensorChar y.toLinearMap (tensorChar x.toLinearMap g) := by rw [hxg, rightUnit]
    _ = tensorChar (tensorChar y.toLinearMap x.toLinearMap) g := (assocChar _ _ _).symm
    _ = g := by rw [hyx, leftUnit]
  have hxy : tensorChar x.toLinearMap y.toLinearMap = Coalgebra.counit := by rw [hyg, hxg]
  have he : normalWord x y (1, 1) = normalWord x y (0, 0) := by
    simp only [normalWord, tensorPow, rightUnit, hxy]
  have hp := hinj he
  exact Nat.one_ne_zero (congrArg Prod.fst hp)
