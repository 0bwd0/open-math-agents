import OMAStatements.S_mo_319854
import Mathlib

universe u in
theorem OMA.solution : type_of% @OMA.S_mo_319854.main := by
  intro R _ hP
  obtain ⟨P, hproj, hsep, hcomm⟩ := hP
  refine ⟨P, ?_, hproj, hsep, hcomm⟩
  -- the trace ideal contains 1
  let I : Submodule R R := Submodule.span R {x | ∃ (φ : P →ₗ[R] R) (a : P), φ a = x}
  have h1 : (1 : R) ∈ I := by
    have key := (CategoryTheory.isSeparator_def P).1 hsep
      (ModuleCat.ofHom I.mkQ) (0 : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ I)) (by
        intro h
        ext y
        simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
          ModuleCat.hom_ofHom, Submodule.mkQ_apply, CategoryTheory.Limits.comp_zero, ModuleCat.hom_zero,
          LinearMap.zero_apply]
        rw [Submodule.Quotient.mk_eq_zero]
        exact Submodule.subset_span ⟨h.hom, y, rfl⟩)
    have := congrArg (fun k => k.hom (1 : R)) key
    simp only [ModuleCat.hom_ofHom, Submodule.mkQ_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at this
    exact (Submodule.Quotient.mk_eq_zero I).1 this
  obtain ⟨n, c, g, hg⟩ := Submodule.mem_span_set'.mp h1
  have hg' : ∀ i, ∃ (φ : P →ₗ[R] R) (a : P), φ a = (g i : R) := fun i => (g i).2
  choose φ a hφa using hg'
  let b : Fin n → P := fun i => c i • a i
  have hsum : ∑ i, φ i (b i) = 1 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [b, hφa]
  have hid : ∀ (i j : Fin n) (z : P),
      (φ i (b j) * φ j z) • b i = (φ j (b j) * φ i (b i)) • z := by
    intro i j z
    have := LinearMap.congr_fun
      (hcomm (LinearMap.smulRight (φ j) (b i)) (LinearMap.smulRight (φ i) z)) (b j)
    simpa [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_smul] using this
  rw [Module.finite_def, Submodule.fg_def]
  refine ⟨Set.range b, Set.finite_range b, eq_top_iff.mpr fun z _ => ?_⟩
  have hz : z = ∑ j, ∑ i, (φ i (b j) * φ j z) • b i := by
    calc z = (∑ j, φ j (b j)) • ((∑ i, φ i (b i)) • z) := by rw [hsum, one_smul, one_smul]
      _ = ∑ j, ∑ i, (φ j (b j) * φ i (b i)) • z := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul]
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        rw [hid]
  rw [hz]
  exact Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
