import OMAStatements.S_mo_356272

open LinearMap

namespace OMA.X_mo_356272

private noncomputable def spanEquiv (R : Type*) [CommRing R] [IsDomain R] (r : R)
    (hr : r ≠ 0) : R ≃ₗ[R] Ideal.span ({r} : Set R) :=
  LinearEquiv.ofBijective
    (((LinearMap.id : R →ₗ[R] R).smulRight r).codRestrict (Ideal.span {r})
      (fun x => Ideal.mem_span_singleton.mpr ⟨x, mul_comm x r⟩))
    ⟨fun _ _ h => mul_right_cancel₀ hr (congrArg Subtype.val h), by
      intro x
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp x.2
      exact ⟨a, Subtype.ext (by change a * r = x.1; rw [ha, mul_comm])⟩⟩

private theorem spanEquiv_apply (R : Type*) [CommRing R] [IsDomain R] (r : R)
    (hr : r ≠ 0) (x : R) : ((spanEquiv R r hr x : Ideal.span ({r} : Set R)) : R) = x * r := rfl

private theorem map_at_one (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (f : R →ₗ[R] M) (a : R) : f a = a • f 1 := by
  rw [← map_smul, smul_eq_mul, mul_one]

end OMA.X_mo_356272

open OMA.X_mo_356272

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h I _ g
    obtain ⟨f, hf⟩ := Module.Baer.of_injective h I g
    exact ⟨f, fun x => hf x x.2⟩
  · intro h r hr m
    let I : Ideal R := Ideal.span {r}
    let e := spanEquiv R r hr
    let g : I →ₗ[R] M := (LinearMap.toSpanSingleton R M m).comp e.symm.toLinearMap
    have hfg : I.FG := Submodule.fg_span (Set.finite_singleton r)
    obtain ⟨f, hf⟩ := h I hfg g
    have he := hf (e 1)
    change f ((e 1 : I) : R) = (LinearMap.toSpanSingleton R M m) (e.symm (e 1)) at he
    rw [spanEquiv_apply, one_mul, e.symm_apply_apply] at he
    refine ⟨f 1, ?_⟩
    simpa [map_at_one R M f r] using he
  · intro hPID hD
    letI : IsPrincipalIdealRing R := hPID
    apply Module.Baer.injective
    intro I g
    obtain ⟨r, rfl⟩ := Submodule.IsPrincipal.principal I
    by_cases hr : r = 0
    · subst r
      refine ⟨0, fun x hx => ?_⟩
      have hx0 : x = 0 := by simpa [Ideal.span_singleton_eq_bot] using hx
      subst x
      have he : (⟨0, hx⟩ : Ideal.span ({(0 : R)} : Set R)) = 0 := Subtype.ext rfl
      simp only [he, LinearMap.zero_apply, map_zero]
    · let I : Ideal R := Ideal.span {r}
      let e := spanEquiv R r hr
      obtain ⟨m, hm⟩ := hD r hr (g (e 1))
      change r • m = g (e 1) at hm
      refine ⟨LinearMap.toSpanSingleton R M m, fun x hx => ?_⟩
      let a := e.symm (⟨x,hx⟩ : I)
      have he : e a = ⟨x,hx⟩ := e.apply_symm_apply _
      have ha : a * r = x := (spanEquiv_apply R r hr a).symm.trans (congrArg Subtype.val he)
      change x • m = g ⟨x,hx⟩
      rw [← he, ← ha, mul_smul, hm]
      exact (map_at_one R M (g.comp e.toLinearMap) a).symm
