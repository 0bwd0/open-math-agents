import OMAStatements.S_mo_39474
import Mathlib

namespace OMA.M39474

private def Maps (A B : Type) [CommRing A] [CommRing B] (E D : List (A × A)) :=
  { f : A →ₙ+* B // (∀ q ∈ E, f q.1 = f q.2) ∧ (∀ q ∈ D, f q.1 ≠ f q.2) }

private instance (A B : Type) [CommRing A] [CommRing B] [Finite A] [Finite B] (E D : List (A × A)) : Finite (Maps A B E D) := by
  letI : Finite (A →ₙ+* B) := Finite.of_injective _ (DFunLike.coe_injective : Function.Injective (fun f : A →ₙ+* B => (f : A → B)))
  unfold Maps
  infer_instance

private def prodMap {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (E : List (A × A)) :
    Maps A (B × C) E [] ≃ Maps A B E [] × Maps A C E [] where
  toFun f := (⟨(NonUnitalRingHom.fst B C).comp f.val, fun q h => congrArg Prod.fst (f.property.1 q h), by simp⟩,
              ⟨(NonUnitalRingHom.snd B C).comp f.val, fun q h => congrArg Prod.snd (f.property.1 q h), by simp⟩)
  invFun f := ⟨f.1.val.prod f.2.val, fun q h => Prod.ext (f.1.property.1 q h) (f.2.property.1 q h), by simp⟩
  left_inv f := by
    apply Subtype.ext
    apply DFunLike.ext _ _
    intro x
    rfl
  right_inv f := by
    apply Prod.ext
    · apply Subtype.ext
      apply DFunLike.ext _ _
      intro x
      rfl
    · apply Subtype.ext
      apply DFunLike.ext _ _
      intro x
      rfl

private def transport {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (e : B ≃+* C) (E : List (A × A)) :
    Maps A B E [] ≃ Maps A C E [] where
  toFun f := ⟨e.toRingHom.toNonUnitalRingHom.comp f.val, fun q h => congrArg e (f.property.1 q h), by simp⟩
  invFun f := ⟨e.symm.toRingHom.toNonUnitalRingHom.comp f.val, fun q h => congrArg e.symm (f.property.1 q h), by simp⟩
  left_inv f := Subtype.ext (DFunLike.ext _ _ fun x => e.symm_apply_apply _)
  right_inv f := Subtype.ext (DFunLike.ext _ _ fun x => e.apply_symm_apply _)

private theorem splitCount {A B : Type} [CommRing A] [CommRing B] [Finite A] [Finite B]
    (q : A × A) (E D : List (A × A)) : Nat.card (Maps A B E D) =
    Nat.card (Maps A B (q::E) D) + Nat.card (Maps A B E (q::D)) := by
  classical
  let t := Maps A B E D
  let P : t → Prop := fun f => f.val q.1 = f.val q.2
  let eqv : {f : t // P f} ≃ Maps A B (q::E) D := {
    toFun := fun f => ⟨f.val.val, by simpa using And.intro f.property f.val.property.1, f.val.property.2⟩
    invFun := fun f => ⟨⟨f.val, fun a h => f.property.1 a (List.mem_cons_of_mem _ h), f.property.2⟩, f.property.1 q (by simp)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let neqv : {f : t // ¬ P f} ≃ Maps A B E (q::D) := {
    toFun := fun f => ⟨f.val.val, f.val.property.1, by simpa using And.intro f.property f.val.property.2⟩
    invFun := fun f => ⟨⟨f.val, f.property.1, fun a h => f.property.2 a (List.mem_cons_of_mem _ h)⟩, f.property.2 q (by simp)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact (Nat.card_congr ((Equiv.sumCompl P).symm.trans (Equiv.sumCongr eqv neqv))).trans Nat.card_sum

end OMA.M39474
open OMA.M39474

theorem OMA.solution : type_of% @OMA.S_mo_39474.main := by
  classical
  intro p n hp hn R S _ _ _ _ _ _
  constructor
  · rintro ⟨T, _, _, _, ⟨e⟩⟩
    have counts (D E : List (R × R)) : Nat.card (Maps R R E D) = Nat.card (Maps R S E D) := by
      induction D generalizing E with
      | nil =>
        let z : Maps R T E [] := ⟨0, by simp, by simp⟩
        have pos := @Nat.card_pos (Maps R T E []) ⟨z⟩ inferInstance
        have h := Nat.card_congr ((prodMap (A := R) (B := R) (C := T) E).symm.trans ((transport e.toRingEquiv E).trans (prodMap E)))
        rw [Nat.card_prod, Nat.card_prod] at h
        exact Nat.eq_of_mul_eq_mul_right pos h
      | cons q D ih =>
        have a := splitCount (B := R) q E D
        have b := splitCount (B := S) q E D
        rw [ih E, ih (q::E)] at a
        omega
    letI : Fintype (R × R) := Fintype.ofFinite _
    let d := (Finset.univ.filter (fun q : R × R => q.1 ≠ q.2)).toList
    have mem (q : R × R) : q ∈ d ↔ q.1 ≠ q.2 := by simp [d]
    let i : Maps R R [] d := ⟨NonUnitalRingHom.id R, by simp, fun q h => (mem q).mp h⟩
    have pos := @Nat.card_pos (Maps R R [] d) ⟨i⟩ inferInstance
    rw [counts d []] at pos
    obtain ⟨f⟩ := Nat.card_pos_iff.mp pos |>.1
    have inj : Function.Injective f.val := fun a b h => by
      by_contra ne
      exact f.property.2 (a,b) ((mem _).mpr ne) h
    have h := Nat.card_congr e.toEquiv
    rw [Nat.card_prod, Nat.card_prod] at h
    have cards := Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := T)) h
    let equiv := Equiv.ofBijective f.val (inj.bijective_of_nat_card_le cards.ge)
    let re : R ≃+* S := { equiv with map_add' := f.val.map_add, map_mul' := f.val.map_mul }
    exact ⟨{ re with commutes' := fun x => DFunLike.congr_fun (Subsingleton.elim (re.toRingHom.comp (algebraMap _ R)) (algebraMap _ S)) x }⟩
  · rintro ⟨e⟩
    exact ⟨R, inferInstance, inferInstance, inferInstance, ⟨e.prodCongr (AlgEquiv.refl)⟩⟩
