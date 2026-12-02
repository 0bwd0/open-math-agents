import OMAStatements.S_mo_282245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282245.main := by
  intro g Λ b r _ E R _ _ _ _ d pos _ leftBlock rightBlock
  constructor
  · intro hbij i
    obtain ⟨x, hx⟩ := hbij.2 (b.coord (Sum.inl i))
    have h := leftBlock x i
    rw [hx] at h
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h
    have h1 : d i ∣ 1 := ⟨-(b.equivFun x (Sum.inr i)), by linarith⟩
    exact Int.eq_one_of_dvd_one (pos i).le h1
  · intro hd
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      apply b.equivFun.injective
      rw [map_zero]
      funext j
      rcases j with i | i
      · have h := rightBlock x i
        rw [hx, hd i] at h
        simp only [LinearMap.zero_apply, one_mul] at h
        simpa using h.symm
      · have h := leftBlock x i
        rw [hx, hd i] at h
        simp only [LinearMap.zero_apply, one_mul] at h
        simpa using (neg_eq_zero.mp h.symm)
    · intro f
      refine ⟨b.equivFun.symm (Sum.elim (fun i => f (b (Sum.inr i)))
        (fun i => -f (b (Sum.inl i)))), ?_⟩
      apply b.ext
      intro j
      rcases j with i | i
      · rw [leftBlock, hd i, LinearEquiv.apply_symm_apply]
        simp
      · rw [rightBlock, hd i, LinearEquiv.apply_symm_apply]
        simp

