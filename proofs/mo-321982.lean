import OMAStatements.S_mo_321982
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_321982.main := by
  intro X _ _ _ h D hD hdisc
  classical
  by_contra hc
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense X
  have hcl : ∀ S : Set D, IsClosed (Subtype.val '' S : Set X) := fun S =>
    hD.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete S)
  have hsep : ∀ S : Set D, ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Subtype.val '' S ⊆ U ∧
      Subtype.val '' Sᶜ ⊆ V ∧ Disjoint U V := fun S =>
    normal_separation (hcl S) (hcl Sᶜ)
      ((Set.disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right)
  choose U V hU hV hSU hSV hUV using hsep
  let f : Set D → Set Q := fun S => {q | q.1 ∈ U S}
  have hsub : ∀ S T, f S = f T → S ⊆ T := by
    intro S T hST d hdS
    by_contra hdT
    have h1 : d.1 ∈ U S := hSU S ⟨d, hdS, rfl⟩
    have h2 : d.1 ∈ V T := hSV T ⟨d, hdT, rfl⟩
    obtain ⟨q, hq1, hqQ⟩ := hQd.inter_open_nonempty (U S ∩ V T) ((hU S).inter (hV T)) ⟨d, h1, h2⟩
    have hm : (⟨q, hqQ⟩ : Q) ∈ f S := hq1.1
    rw [hST] at hm
    exact Set.disjoint_left.1 (hUV T) hm hq1.2
  have hf : Function.Injective f := fun S T hST =>
    le_antisymm (hsub S T hST) (hsub T S hST.symm)
  have h1 := Cardinal.mk_le_of_injective hf
  rw [Cardinal.mk_set, Cardinal.mk_set] at h1
  have hQ : Cardinal.mk Q ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hQc.to_subtype
  have hD1 : Cardinal.aleph 1 ≤ Cardinal.mk D := by
    rw [← Cardinal.le_aleph0_iff_set_countable, not_le] at hc
    rw [← Cardinal.succ_aleph0]
    exact Order.succ_le_of_lt hc
  have h2 : (2 : Cardinal.{0}) ^ Cardinal.aleph 1 ≤ 2 ^ Cardinal.aleph0 :=
    (Cardinal.power_le_power_left two_ne_zero hD1).trans
      (h1.trans (Cardinal.power_le_power_left two_ne_zero hQ))
  exact absurd h (not_lt.2 h2)
