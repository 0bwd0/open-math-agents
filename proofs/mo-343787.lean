import OMAStatements.S_mo_343787
import Mathlib

open OMA.S_mo_343787

theorem OMA.solution : type_of% @OMA.S_mo_343787.main := by
  intro A _ _ B _ l r C _ g
  let N := AddSubgroup.closure (relations B l r)
  let q := QuotientAddGroup.mk' N
  let G := DirectSum.toAddMonoid g
  constructor
  · intro hc
    have hk : N ≤ G.ker := by
      apply (AddSubgroup.closure_le _).2
      rintro z ⟨a,b,x,rfl⟩
      change G _ = 0
      simp [G, hc a b x]
    let h := QuotientAddGroup.lift N G hk
    have hh : ∀ a x, h (incl B l r a x) = g a x := by
      intro a x
      exact DirectSum.toAddMonoid_of g a x
    refine ⟨h, hh, ?_⟩
    intro j hj
    have e : j.comp q = h.comp q := DirectSum.addHom_ext (fun a x => (hj a x).trans (hh a x).symm)
    apply DFunLike.ext
    intro z
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective N z
    exact DFunLike.congr_fun e y
  · rintro ⟨h,hh,_⟩ a b x
    have e : incl B l r (a+b) x = incl B l r a (l a b x) + incl B l r b (r a b x) := by
      change q _ = q _ + q _
      rw [← map_add]
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      exact AddSubgroup.subset_closure ⟨a,b,x,rfl⟩
    rw [← hh, e, map_add, hh, hh]
