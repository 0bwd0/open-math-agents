import OMAStatements.S_mo_356272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _ F D
  refine ⟨fun hinj I _ g => by
    obtain ⟨g', hg'⟩ := Module.Baer.of_injective hinj I g
    exact ⟨g', fun x => hg' x x.2⟩, fun hF => ?_, fun hP hD => ?_⟩
  · intro r hr m
    let e := LinearEquiv.toSpanNonzeroSingleton R R r hr
    let g : (Ideal.span {r} : Ideal R) →ₗ[R] M :=
      (LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap
    obtain ⟨h, hh⟩ := hF (Ideal.span {r}) (Submodule.fg_span_singleton r) g
    refine ⟨h 1, ?_⟩
    have h1 := hh ⟨r, Ideal.mem_span_singleton_self r⟩
    have he : e.symm ⟨r, Ideal.mem_span_singleton_self r⟩ = 1 := by
      rw [LinearEquiv.symm_apply_eq]
      ext; simp [e]
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.toSpanSingleton_apply] at h1
    rw [he, one_smul] at h1
    show r • h 1 = m
    rw [← h1, ← map_smul, smul_eq_mul, mul_one]
  · apply Module.Baer.injective
    intro I g
    have hI := (Submodule.IsPrincipal.span_singleton_generator I).symm
    set a := Submodule.IsPrincipal.generator I
    have ha : a ∈ I := Submodule.IsPrincipal.generator_mem I
    by_cases ha0 : a = 0
    · refine ⟨0, fun x hx => ?_⟩
      rw [hI, ha0] at hx
      simp only [Submodule.span_singleton_eq_bot.mpr rfl, Submodule.mem_bot] at hx
      subst hx
      rw [show (⟨0, hx⟩ : I) = 0 from rfl]; exact (map_zero g).symm
    · obtain ⟨y, hy⟩ := hD a ha0 (g ⟨a, ha⟩)
      refine ⟨LinearMap.toSpanSingleton R M y, fun x hx => ?_⟩
      have hx' := hx
      rw [hI, Submodule.mem_span_singleton] at hx'
      obtain ⟨c, rfl⟩ := hx'
      simp only [LinearMap.toSpanSingleton_apply]
      simp only at hy
      rw [smul_assoc, hy, ← map_smul]
      rfl
