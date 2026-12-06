import OMAStatements.S_mo_309273
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_309273.main := by
  intro F Ω _ _ _ _ _
  haveI : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  have hK' : ∀ s : AlgebraicClosure F,
      IsIntegral ℚ s ∧ ((minpoly ℚ s).map (algebraMap ℚ Ω)).Splits :=
    fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩
  have hroot : ∀ (f : AlgebraicClosure F →ₐ[ℚ] Ω) x, f x ∈ (minpoly ℚ x).rootSet Ω := by
    intro f x
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero (hK' x).1, ?_⟩
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have part3 : ∀ x : AlgebraicClosure F,
      Set.range (fun f : AlgebraicClosure F →ₐ[ℚ] Ω => f x) = (minpoly ℚ x).rootSet Ω := by
    intro x
    ext y
    constructor
    · rintro ⟨f, rfl⟩
      exact hroot f x
    · intro hy
      obtain ⟨-, hy0⟩ := mem_rootSet.1 hy
      obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval hK' hy0
      exact ⟨φ, hφ⟩
  refine ⟨IntermediateField.nonempty_algHom_of_splits hK', ?_, part3⟩
  intro f g
  have hsub : ∀ x, ∃ z, f z = g x := by
    intro x
    classical
    have hsep : (minpoly ℚ x).Separable := (minpoly.irreducible (hK' x).1).separable
    have c1 : Fintype.card ((minpoly ℚ x).rootSet (AlgebraicClosure F)) = (minpoly ℚ x).natDegree :=
      card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
    have c2 : Fintype.card ((minpoly ℚ x).rootSet Ω) = (minpoly ℚ x).natDegree :=
      card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
    let m : (minpoly ℚ x).rootSet (AlgebraicClosure F) → (minpoly ℚ x).rootSet Ω :=
      fun r => ⟨f r, by
        have hr := mem_rootSet.1 r.2
        rw [mem_rootSet]
        exact ⟨hr.1, by rw [Polynomial.aeval_algHom_apply, hr.2, map_zero]⟩⟩
    have hm : Function.Injective m := by
      intro a b hab
      apply Subtype.ext
      exact f.toRingHom.injective (congrArg Subtype.val hab)
    have hbij : Function.Bijective m :=
      (Fintype.bijective_iff_injective_and_card m).2 ⟨hm, c1.trans c2.symm⟩
    obtain ⟨r, hr⟩ := hbij.2 ⟨g x, hroot g x⟩
    exact ⟨r.1, congrArg Subtype.val hr⟩
  have hinj : Function.Injective f := f.toRingHom.injective
  let e := AlgEquiv.ofInjective f hinj
  have hmem : ∀ x, g x ∈ f.range := fun x => by
    obtain ⟨z, hz⟩ := hsub x
    exact ⟨z, hz⟩
  let σ0 : AlgebraicClosure F →ₐ[ℚ] AlgebraicClosure F :=
    e.symm.toAlgHom.comp (g.codRestrict f.range hmem)
  have hσ0 : ∀ x, f (σ0 x) = g x := by
    intro x
    have := e.apply_symm_apply (g.codRestrict f.range hmem x)
    have h2 := congrArg Subtype.val this
    exact h2
  have hbij : Function.Bijective σ0 := Algebra.IsAlgebraic.algHom_bijective σ0
  refine ⟨AlgEquiv.ofBijective σ0 hbij, AlgHom.ext fun x => hσ0 x, ?_⟩
  intro σ' hσ'
  ext x
  apply hinj
  have h1 := congrArg (fun h => h x) hσ'
  simp only [AlgHom.comp_apply] at h1
  rw [AlgEquiv.ofBijective_apply, hσ0]
  exact h1
