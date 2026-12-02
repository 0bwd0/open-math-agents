import OMAStatements.S_mo_503640
import Mathlib
open OMA.S_mo_503640 in
theorem OMA.solution : type_of% @OMA.S_mo_503640.main := by
  refine ⟨?_, ?_⟩
  · intro k V _ _ _ q ⟨v, hv⟩
    ext a
    simp only [Set.mem_univ, iff_true]
    -- unit from a vector with nonzero norm
    have mkU : ∀ w : V, q w ≠ 0 → ∃ u : (CliffordAlgebra q)ˣ, u ∈ P q ∧
        (u : CliffordAlgebra q) = CliffordAlgebra.ι q w := by
      intro w hw
      refine ⟨⟨CliffordAlgebra.ι q w, CliffordAlgebra.ι q w * algebraMap k _ (q w)⁻¹, ?_, ?_⟩, ?_, rfl⟩
      · rw [← mul_assoc, CliffordAlgebra.ι_sq_scalar, ← map_mul, mul_inv_cancel₀ hw, map_one]
      · rw [mul_assoc, Algebra.commutes, ← mul_assoc, CliffordAlgebra.ι_sq_scalar, ← map_mul,
          mul_inv_cancel₀ hw, map_one]
      · exact Subgroup.subset_closure ⟨w, hw, rfl⟩
    have haw : q ((a : k) • v) ≠ 0 := by
      rw [QuadraticMap.map_smul]
      exact mul_ne_zero (mul_ne_zero a.ne_zero a.ne_zero) hv
    obtain ⟨u1, hu1, e1⟩ := mkU _ haw
    obtain ⟨u2, hu2, e2⟩ := mkU _ hv
    have key : scalarUnit q a = u1 * u2⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      ext
      simp only [scalarUnit, Units.val_mul, Units.coe_map, e1, e2]
      rw [map_smul, Algebra.smul_def]
      rfl
    show scalarUnit q a ∈ P q
    rw [key]
    exact mul_mem hu1 (inv_mem hu2)
  · refine ⟨ZMod 3, ZMod 3, inferInstance, inferInstance, inferInstance, 0, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · rw [ZMod.ringChar_zmod_n]; decide
      · intro a
        have h3 : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
        rcases h3 _ a.ne_zero with h | h
        · left; exact ⟨1, Units.ext (by simp [h])⟩
        · right; exact ⟨1, Units.ext (by simp [h])⟩
    · have hP : P (0 : QuadraticForm (ZMod 3) (ZMod 3)) = ⊥ := by
        unfold P
        convert Subgroup.closure_empty
        ext u
        simp
      intro a
      have h3 : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
      rcases h3 _ a.ne_zero with h | h
      · left
        have : a = 1 := Units.ext h
        subst this
        simp only [kZero, Set.mem_setOf_eq, scalarUnit, map_one]; exact one_mem _
      · right
        have : -a = 1 := Units.ext (by simp [h])
        rw [this]
        simp only [kZero, Set.mem_setOf_eq, scalarUnit, map_one]; exact one_mem _
    · intro h
      have hm : (-1 : (ZMod 3)ˣ) ∈ kZero (0 : QuadraticForm (ZMod 3) (ZMod 3)) := by
        rw [h]; trivial
      have hP : P (0 : QuadraticForm (ZMod 3) (ZMod 3)) = ⊥ := by
        unfold P
        convert Subgroup.closure_empty
        ext u
        simp
      simp only [kZero, Set.mem_setOf_eq, hP, Subgroup.mem_bot] at hm
      have hv := congrArg (fun u : (CliffordAlgebra (0 : QuadraticForm (ZMod 3) (ZMod 3)))ˣ =>
        CliffordAlgebra.lift (0 : QuadraticForm (ZMod 3) (ZMod 3))
          ⟨(0 : ZMod 3 →ₗ[ZMod 3] ZMod 3), by intro m; simp⟩ (u : CliffordAlgebra _)) hm
      simp [scalarUnit] at hv
      revert hv; decide
