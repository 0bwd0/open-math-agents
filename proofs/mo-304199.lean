import OMAStatements.S_mo_304199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_304199.main := by
  intro R _ h _ e V p l _ hl hc hV
  classical
  let : NeZero l := ⟨hl.ne'⟩
  let f : R →+ (Fin h → ZMod l) := AddMonoidHom.pi fun i =>
    (Int.castAddHom (ZMod l)).comp ((Pi.evalAddMonoidHom _ i).comp e.toAddMonoidHom)
  have hf (x : R) (i : Fin h) : f x i = (e x i : ZMod l) := rfl
  have sur : Function.Surjective f := by
    intro y
    refine ⟨e.symm (fun i => (y i).val), ?_⟩
    ext i
    simp [hf]
  have sub : f.ker ≤ V.toAddSubgroup := by
    intro x hx
    have hx' : f x = 0 := hx
    have hd (i : Fin h) : (l : ℤ) ∣ e x i := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      exact congrFun hx' i
    choose a ha using hd
    have he : x = l • e.symm a := by
      apply e.injective
      rw [map_nsmul, e.apply_symm_apply]
      ext i
      change e x i = l • a i
      simpa [nsmul_eq_mul] using ha i
    rw [he, nsmul_eq_mul]
    exact V.mul_mem_right _ hV
  have idx : f.ker.index = l ^ h := by
    rw [AddSubgroup.index_eq_card, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv]
    simp [Nat.card_eq_fintype_card]
  have dv : V.toAddSubgroup.index ∣ l ^ h := idx ▸ AddSubgroup.index_dvd_of_le sub
  exact ⟨⟨fun hz => by rw [hz] at dv; simp [hl.ne'] at dv⟩,
    (hc.pow_right h).of_dvd_right dv⟩
