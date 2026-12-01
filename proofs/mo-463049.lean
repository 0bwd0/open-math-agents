import OMAStatements.S_mo_463049
import Mathlib
open OMA.S_mo_463049
 theorem OMA.solution : type_of% @OMA.S_mo_463049.main := by
  intro G H X Y _ _ _ _ _ _ _ _ P stable
  classical
  letI := admissibleAction P stable
  let A := {f // P f}
  change Nat.card (Quotient (MulAction.orbitRel (G × H) A)) = _
  rw [Nat.card_eq_fintype_card]
  have burn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G × H) A
  have term (k : G × H) : Fintype.card (MulAction.fixedBy A k) = ∑ f : X → Y, if P f ∧ (∀ x, f (k.1 • x) = k.2 • f x) then 1 else 0 := by
    let Q (f : X → Y) := P f ∧ ∀ x, f (k.1 • x) = k.2 • f x
    let e : MulAction.fixedBy A k ≃ {f // Q f} := {
      toFun := fun a => ⟨a.val.val, a.val.property, fun x => by
        have h := congrFun (congrArg Subtype.val a.property) (k.1 • x)
        change k.2 • a.val.val (k.1⁻¹ • k.1 • x) = a.val.val (k.1 • x) at h
        simpa using h.symm⟩
      invFun := fun b => ⟨⟨b.val,b.property.1⟩, Subtype.ext (funext fun x => by
        have h := b.property.2 (k.1⁻¹ • x)
        change k.2 • b.val (k.1⁻¹ • x) = b.val x
        simpa using h.symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_subtype]
    simp [Q, Finset.sum_boole]
  simp_rw [term] at burn
  rw [burn, Nat.mul_div_cancel _ (Fintype.card_pos)]
