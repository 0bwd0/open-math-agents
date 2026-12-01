import OMAStatements.S_mo_334001

namespace OMA.X_mo_334001

open OMA.S_mo_334001

/-- The underlying vector space of the dual numbers is a product of two copies of the field. -/
instance finiteDimensional_dualNumber (k : Type*) [Field k] : FiniteDimensional k (DualNumber k) := by
  let f : k × k →ₗ[k] DualNumber k :=
    { toFun := fun x => (x.1, x.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_surjective f (fun x => ⟨(x.fst, x.snd), rfl⟩)

end OMA.X_mo_334001

open OMA.S_mo_334001 OMA.X_mo_334001 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334001.main) := by
  intro h
  let k := ULift ℚ
  obtain ⟨s, naturality, _, nondegenerate⟩ := h k (DualNumber k)
  have hForm : IsForm k (DualNumber k) k (DualNumber k) := by
    exact ⟨AlgEquiv.refl⟩
  let φ : DualNumber k →ₐ[k] DualNumber k :=
    (TrivSqZeroExt.inlAlgHom k k k).comp (TrivSqZeroExt.fstHom k k k)
  have heps : (DualNumber.eps : DualNumber k) = 0 := by
    apply nondegenerate k (DualNumber k) hForm
    intro a
    calc
      s k (DualNumber k) (DualNumber.eps * a) =
          s k (DualNumber k) (φ (DualNumber.eps * a)) :=
        naturality k (DualNumber k) (DualNumber k) hForm hForm φ _
      _ = 0 := by
        have hφ : φ (DualNumber.eps * a) = 0 := by
          rw [map_mul]
          simp [φ]
        rw [hφ, map_zero]
  exact one_ne_zero (congrArg TrivSqZeroExt.snd heps)
