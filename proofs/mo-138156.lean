import OMAStatements.S_mo_138156
import Mathlib
open scoped TensorProduct
private theorem cyclic {R V : Type*} [Ring R] [AddCommGroup V] [Module R V] [IsSimpleModule R V] {v : V} (hv : v ≠ 0) (w : V) : ∃ a : R, a • v = w := by
  have h := eq_bot_or_eq_top (LinearMap.toSpanSingleton R V v).range
  rcases h with h|h
  · exfalso
    apply hv
    have hh : v ∈ (LinearMap.toSpanSingleton R V v).range := ⟨1, by simp⟩
    simpa [h] using hh
  · exact LinearMap.range_eq_top.mp h w

theorem OMA.solution : type_of% @OMA.S_mo_138156.main := by
  classical
  intro A B M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ act hr
  obtain ⟨r,f,u,hf,hu,hr⟩ := hr
  let e := Module.Free.chooseBasis ℂ N
  let E := TensorProduct.equivFinsuppOfBasisRight (M := M) e
  have extn (x y : M ⊗[ℂ] N) (h : ∀ i, E x i = E y i) : x = y := E.injective (Finsupp.ext h)
  have purec (m : M) (n : N) (i) : E (m ⊗ₜ[ℂ] n) i = e.repr n i • m := TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply e m n i
  have coeff (a : A) (x : M ⊗[ℂ] N) (i) : E ((a ⊗ₜ[ℂ] (1:B)) • x) i = a • E x i := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul m n =>
      rw [act,one_smul,purec,purec]
      letI : SMulCommClass ℂ A M := IsScalarTower.to_smulCommClass
      exact smul_comm _ _ _
    | add x y hx hy => simp [smul_add,hx,hy]
  haveI : Nontrivial M := IsSimpleModule.nontrivial A M
  haveI : Nontrivial N := IsSimpleModule.nontrivial B N
  haveI := e.index_nonempty
  haveI : Nontrivial (M ⊗[ℂ] N) := E.toEquiv.nontrivial
  apply (isSimpleModule_iff _ _).2
  constructor
  intro S
  rcases eq_or_ne S ⊥ with h|h
  · exact Or.inl h
  right
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,hi⟩ : ∃ i, E x i ≠ 0 := by
    by_contra! hh
    exact hx0 (extn _ _ (by simpa using hh))
  obtain ⟨v,hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra! hh
    exact hf (LinearMap.ext hh)
  obtain ⟨a,ha⟩ := cyclic (R := A) hi v
  let y := (a ⊗ₜ[ℂ] (1:B)) • x
  let z := (r ⊗ₜ[ℂ] (1:B)) • y
  have hz : z ∈ S := S.smul_mem _ (S.smul_mem _ hx)
  let n := e.repr.symm (Finsupp.mapRange f (by simp) (E y))
  have hn (j) : e.repr n j = f (E y j) := by simp [n]
  have hzn : z = u ⊗ₜ[ℂ] n := by
    apply extn
    intro j
    rw [purec,hn]
    exact (coeff r y j).trans (hr _)
  have hn0 : n ≠ 0 := by
    intro hn0
    apply hv
    simpa [hn0,y,coeff,ha] using (hn i).symm
  rw [hzn] at hz
  apply top_unique
  intro t ht
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | tmul m n' =>
    obtain ⟨a',ha'⟩ := cyclic (R := A) hu m
    obtain ⟨b',hb'⟩ := cyclic (R := B) hn0 n'
    simpa [act,ha',hb'] using S.smul_mem (a' ⊗ₜ[ℂ] b') hz
  | add _ _ h1 h2 => exact S.add_mem h1 h2
