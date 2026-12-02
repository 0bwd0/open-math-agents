import OMAStatements.S_mo_38035
import Mathlib
open OMA.S_mo_38035 TensorProduct
open scoped TensorProduct
theorem OMA.solution : type_of% @OMA.S_mo_38035.main := by
  intro K H A _ _ _ _ _ _ _ _ _ hc act hu hm
  let S := Submodule.span K ({1} : Set H)
  obtain ⟨p,hp,hc'⟩ := hc S (by
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    refine ⟨c • ((1:H) ⊗ₜ[K] (⟨1,Submodule.subset_span (by simp)⟩ : S)), ?_⟩
    simp [Algebra.TensorProduct.one_def])
  let f := (Coalgebra.counit (R := K)).comp (S.subtype.comp p)
  let g : D K H →ₗ[K] K := LinearMap.applyₗ 1
  let i := (TensorProduct.mk K (A ⊗[K] H) (D K H)).flip Coalgebra.counit |>.comp ((TensorProduct.mk K A H).flip 1)
  let q := (TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map LinearMap.id f)
  let r := (TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map q g)
  refine ⟨i,r,?_,?_,?_⟩
  · have h1 : (p 1 : H) = 1 := congrArg Subtype.val (hp ⟨1, Submodule.subset_span (by simp)⟩)
    ext a
    simp [i,r,q,g,f,h1]
  · intro a b
    simp [i,leftA,rightA,twist,slice,Algebra.TensorProduct.one_def]
  · intro b x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simpa [mul_add,add_mul,hx.1,hx.2,hy.1,hy.2]
    | tmul t d =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simpa [TensorProduct.add_tmul,mul_add,add_mul,hx.1,hx.2,hy.1,hy.2]
      | tmul a h =>
        let F : H ⊗[K] H →ₗ[K] A := (LinearMap.mul K A a).comp ((TensorProduct.rid K A).toLinearMap.comp (TensorProduct.map (slice act.toLinearMap b) Coalgebra.counit))
        have key := congrArg F (hc' h)
        have aux (t : H ⊗[K] H) : q (TensorProduct.map (LinearMap.mul' K A) LinearMap.id ((TensorProduct.assoc K A A H).symm (a ⊗ₜ[K] TensorProduct.map (slice act.toLinearMap b) LinearMap.id t))) = F (TensorProduct.map LinearMap.id (S.subtype.comp p) t) := by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add x y hx hy => simp [TensorProduct.tmul_add,hx,hy]
          | tmul x y => simp [F,q,f,mul_smul_comm]
        obtain ⟨c,hcval⟩ := Submodule.mem_span_singleton.mp (p h).property
        have val : F (Coalgebra.comul (R := K) (p h : H)) = f h • (a*b) := by
          simp [F,f,← hcval,slice,Algebra.TensorProduct.one_def,mul_smul_comm]
        constructor
        · simp [leftA,r,q,g,mul_smul_comm]
        · simp only [rightA,r,map_tmul,LinearMap.comp_apply,LinearMap.id_apply,twist,LinearEquiv.coe_coe,TensorProduct.rid_tmul,aux,key,val, q,smul_mul_assoc]
