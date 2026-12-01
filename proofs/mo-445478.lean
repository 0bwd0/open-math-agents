import OMAStatements.S_mo_445478
import Mathlib

namespace RegularForm
variable {L : Type*} [Order.Frame L]
private def tile (u v : L) : Nucleus L where
  toFun x := (u ⊔ x) ⊓ (v ⇨ x)
  map_inf' x y := by simp only [sup_inf_left, himp_inf_distrib]; ac_rfl
  idempotent' x := by
    apply le_inf
    · exact inf_le_left.trans (sup_le le_sup_left inf_le_left)
    · apply inf_le_right.trans
      calc
        v ⇨ (u ⊔ x) ⊓ (v ⇨ x) ≤ v ⇨ v ⇨ x := himp_le_himp_left inf_le_right
        _ = v ⇨ x := by rw [himp_himp, inf_idem]
  le_apply' x := le_inf le_sup_right (le_himp_iff.mpr inf_le_left)

private theorem tile_le (k : Nucleus L) (v : L) : tile (k v) v ≤ k := by
  intro x
  change (k v ⊔ x) ⊓ (v ⇨ x) ≤ k x
  rw [inf_sup_right]
  apply sup_le _ (inf_le_left.trans Nucleus.le_apply)
  calc
    k v ⊓ (v ⇨ x) ≤ k v ⊓ k (v ⇨ x) := inf_le_inf_left _ Nucleus.le_apply
    _ = k (v ⊓ (v ⇨ x)) := Nucleus.map_inf.symm
    _ ≤ k x := k.monotone (by rw [inf_comm]; exact himp_inf_le)

private theorem ortho (j : Nucleus L) (u v : L) :
    Disjoint j (tile u v) ↔ ∀ x, j x ≤ u ⇨ (v ⊔ x) := by
  rw [disjoint_iff_inf_le]
  constructor
  · intro h x
    apply le_himp_iff.mpr
    have e := h (v ⊔ x)
    change j (v ⊔ x) ⊓ ((u ⊔ (v ⊔ x)) ⊓ (v ⇨ (v ⊔ x))) ≤ v ⊔ x at e
    apply le_trans _ e
    exact le_inf (inf_le_left.trans (j.monotone le_sup_right)) (le_inf (inf_le_right.trans le_sup_left) (le_himp_iff.mpr (inf_le_right.trans le_sup_left)))
  · intro h x
    change j x ⊓ ((u ⊔ x) ⊓ (v ⇨ x)) ≤ x
    rw [← inf_assoc, inf_sup_left, inf_sup_right]
    apply sup_le _ (inf_le_left.trans inf_le_right)
    calc
      (j x ⊓ u) ⊓ (v ⇨ x) ≤ (v ⊔ x) ⊓ (v ⇨ x) := inf_le_inf_right _ (le_himp_iff.mp (h x))
      _ ≤ x := by rw [inf_sup_right]; apply sup_le _ inf_le_left; rw [inf_comm]; exact himp_inf_le
end RegularForm

open RegularForm in
theorem OMA.solution : type_of% @OMA.S_mo_445478.main := by
  intro L _ j
  constructor
  · intro hj
    refine ⟨{p | tile p.1 p.2 ≤ jᶜ}, fun x => le_antisymm (le_iInf fun p => (ortho j _ _).mp (le_compl_iff_disjoint_left.mp p.property) x) ?_⟩
    let T := {p : L × L // tile p.1 p.2 ≤ jᶜ}
    let b := ⨅ p : T, p.val.1 ⇨ (p.val.2 ⊔ x)
    change b ≤ j x
    have hd : Disjoint jᶜ (tile b x) := by
      rw [disjoint_iff_inf_le]
      intro y
      change jᶜ y ⊓ ((b ⊔ y) ⊓ (x ⇨ y)) ≤ y
      let q : T := ⟨(jᶜ y,y), tile_le jᶜ y⟩
      have hb : b ≤ jᶜ y ⇨ (y ⊔ x) := iInf_le (fun p : T => p.val.1 ⇨ (p.val.2 ⊔ x)) q
      rw [← inf_assoc, inf_sup_left, inf_sup_right]
      apply sup_le _ (inf_le_left.trans inf_le_right)
      calc
        (jᶜ y ⊓ b) ⊓ (x ⇨ y) ≤ (y ⊔ x) ⊓ (x ⇨ y) := inf_le_inf_right _ (by rw [inf_comm]; exact le_himp_iff.mp hb)
        _ ≤ y := by rw [inf_sup_right]; apply sup_le inf_le_left; rw [inf_comm]; exact himp_inf_le
    have hh := (le_compl_iff_disjoint_left.mpr hd : tile b x ≤ jᶜᶜ) x
    rw [hj] at hh
    exact le_trans (le_inf le_sup_left (le_himp_iff.mpr inf_le_right)) hh
  · rintro ⟨S,hS⟩
    apply le_antisymm _ le_compl_compl
    intro x
    rw [hS]
    apply le_iInf
    intro p
    apply (ortho jᶜᶜ _ _).mp _ x
    have h : Disjoint j (tile p.val.1 p.val.2) := (ortho j _ _).mpr (fun y => by rw [hS]; exact iInf_le _ p)
    exact disjoint_compl_left.mono_right (le_compl_iff_disjoint_left.mpr h)
