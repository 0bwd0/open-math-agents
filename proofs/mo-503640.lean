import OMAStatements.S_mo_503640
import Mathlib

open OMA.S_mo_503640

theorem OMA.solution : type_of% @OMA.S_mo_503640.main := by
  intro k V _ _ _ q ⟨v, hv⟩
  let x := CliffordAlgebra.ι q v
  have hxx : IsUnit (x ^ 2) := by
    rw [pow_two, show x * x = _ from CliffordAlgebra.ι_sq_scalar q v]
    exact (isUnit_iff_ne_zero.mpr hv).map (algebraMap k (CliffordAlgebra q))
  have hx : IsUnit x := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hxx
  obtain ⟨u, hu⟩ := hx
  have hgen : u ∈ P q := Subgroup.subset_closure ⟨v, hv, hu⟩
  apply top_unique
  intro a _
  let b := Units.map (algebraMap k (CliffordAlgebra q)).toMonoidHom a
  change b ∈ P q
  have hab : b * u ∈ P q := by
    apply Subgroup.subset_closure
    refine ⟨(a : k) • v, ?_, ?_⟩
    · simp [QuadraticMap.map_smul, hv, a.ne_zero]
    · change algebraMap k (CliffordAlgebra q) (a : k) * (u : CliffordAlgebra q) = _
      rw [hu, map_smul, Algebra.smul_def]
  simpa using (P q).mul_mem hab ((P q).inv_mem hgen)
