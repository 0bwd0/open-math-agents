import OMAStatements.S_mo_214710
import Mathlib

open OMA.S_mo_214710

theorem OMA.solution : type_of% @OMA.S_mo_214710.main := by
  intro n K M _ _ _ ρ
  classical
  let e : M →ₗ[K] SchurDegree ρ := term ρ id
  have he_eq : ∀ (g : Equiv.Perm (Fin n)) (a : M), e (ρ g a) = term ρ g a := by
    intro g a
    have hmem : Finsupp.single (id ∘ g) a - Finsupp.single id (ρ g a) ∈ relations ρ :=
      Submodule.subset_span ⟨id, g, a, rfl⟩
    have hq : (relations ρ).mkQ (Finsupp.single (id ∘ g) a - Finsupp.single id (ρ g a)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 hmem
    rw [map_sub, sub_eq_zero] at hq
    simpa [e, term, Function.id_comp] using hq.symm
  let f : Word n → M →ₗ[K] M := fun w =>
    if h : Function.Bijective w then (ρ (Equiv.ofBijective w h)).toLinearMap else 0
  let φ : (Word n →₀ M) →ₗ[K] M := Finsupp.lsum K f
  have hker : relations ρ ≤ LinearMap.ker φ := by
    rw [relations, Submodule.span_le]
    rintro z ⟨w, g, a, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [φ, Finsupp.lsum_single]
    by_cases hw : Function.Bijective w
    · have hwg : Function.Bijective (w ∘ g) := hw.comp g.bijective
      simp only [f, dif_pos hw, dif_pos hwg, LinearEquiv.coe_coe]
      have hequiv : Equiv.ofBijective (w ∘ g) hwg = Equiv.ofBijective w hw * g := by
        ext x
        rfl
      rw [hequiv, map_mul]
      rfl
    · have hwg : ¬ Function.Bijective (w ∘ g) := by
        intro h
        apply hw
        have hcomp : w = (w ∘ g) ∘ g.symm := by
          ext x
          simp
        rw [hcomp]
        exact h.comp g.symm.bijective
      simp only [f, dif_neg hw, dif_neg hwg, LinearMap.zero_apply]
  let π : SchurDegree ρ →ₗ[K] M := (relations ρ).liftQ φ hker
  have hleft : ∀ a : M, π (e a) = a := by
    intro a
    simp only [π, e, term, LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply,
      Submodule.liftQ_apply, φ, Finsupp.lsum_single, f, dif_pos Function.bijective_id,
      LinearEquiv.coe_coe]
    have hid : Equiv.ofBijective (id : Word n) Function.bijective_id = 1 := by
      ext x
      rfl
    rw [hid, map_one]
    rfl
  refine ⟨e, Function.LeftInverse.injective hleft, ?_, he_eq⟩
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    refine Submodule.subset_span ⟨1, a, ?_⟩
    simp [e, term]
  · rw [multilinearPart, Submodule.span_le]
    rintro _ ⟨g, a, rfl⟩
    exact ⟨ρ g a, he_eq g a⟩
