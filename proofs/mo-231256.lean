import OMAStatements.S_mo_231256
import Mathlib

private lemma one_notMem_of_isCoatom {R : Type*} [Ring R] {M : Submodule Rᵐᵒᵖ R}
    (hM : IsCoatom M) : (1 : R) ∉ M := by
  intro h1
  apply hM.1
  rw [eq_top_iff]
  intro r _
  have h : MulOpposite.op r • (1 : R) ∈ M := M.smul_mem (MulOpposite.op r) h1
  simpa [op_smul_eq_mul] using h

private lemma not_isUnit_of_mem_isCoatom {R : Type*} [Ring R] {M : Submodule Rᵐᵒᵖ R}
    (hM : IsCoatom M) {x : R} (hx : x ∈ M) : ¬ IsUnit x := by
  rintro ⟨u, rfl⟩
  apply one_notMem_of_isCoatom hM
  have h : MulOpposite.op (↑u⁻¹ : R) • (u : R) ∈ M := M.smul_mem _ hx
  simpa [op_smul_eq_mul] using h

private lemma sup_eq_top_of_isCoatom_ne {R : Type*} [Ring R] {M₁ M₂ : Submodule Rᵐᵒᵖ R}
    (hM₁ : IsCoatom M₁) (hM₂ : IsCoatom M₂) (hne : M₁ ≠ M₂) : M₁ ⊔ M₂ = ⊤ := by
  apply hM₁.2
  refine lt_of_le_of_ne le_sup_left ?_
  intro heq
  have hle : M₂ ≤ M₁ := le_sup_right.trans heq.symm.le
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hne rfl
  · exact hM₁.1 (hM₂.2 M₁ hlt)

theorem OMA.solution : type_of% @OMA.S_mo_231256.main := by
  intro R _
  constructor
  · intro h
    by_cases hsub : {M : Submodule Rᵐᵒᵖ R | IsCoatom M}.Subsingleton
    · exact hsub.finite
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨M₁, hM₁, M₂, hM₂, hne⟩ := hsub
      have hsup : M₁ ⊔ M₂ = ⊤ := sup_eq_top_of_isCoatom_ne hM₁ hM₂ hne
      have h1 : (1 : R) ∈ M₁ ⊔ M₂ := by
        rw [hsup]
        trivial
      obtain ⟨x, hxM₁, y, hyM₂, hxy⟩ := Submodule.mem_sup.mp h1
      have hx0 : x ≠ 0 := by
        rintro rfl
        rw [zero_add] at hxy
        exact one_notMem_of_isCoatom hM₂ (hxy ▸ hyM₂)
      have hy0 : y ≠ 0 := by
        rintro rfl
        rw [add_zero] at hxy
        exact one_notMem_of_isCoatom hM₁ (hxy ▸ hxM₁)
      have hfin :
          ({M : Submodule Rᵐᵒᵖ R | IsCoatom M ∧ x ∉ M} ∪
           {M : Submodule Rᵐᵒᵖ R | IsCoatom M ∧ y ∉ M}).Finite :=
        (h x hx0 (not_isUnit_of_mem_isCoatom hM₁ hxM₁)).union
          (h y hy0 (not_isUnit_of_mem_isCoatom hM₂ hyM₂))
      refine hfin.subset ?_
      intro M hM
      by_cases hxM : x ∈ M
      · right
        refine ⟨hM, fun hyM => ?_⟩
        exact one_notMem_of_isCoatom hM (hxy ▸ M.add_mem hxM hyM)
      · exact Or.inl ⟨hM, hxM⟩
  · intro hfin c _ _
    exact hfin.subset (fun _ hM => hM.1)
