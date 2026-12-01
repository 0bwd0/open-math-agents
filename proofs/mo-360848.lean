import OMAStatements.S_mo_360848
import Mathlib
open OMA.S_mo_360848
private abbrev F {P : Type} {n : ℕ} (f : P → Fin n) (v : Fin n) := {x // f x = v}
private def localE {P : Type} {n : ℕ} {d : Fin n → ℕ} (e : P ≃ Stub d) (v : Fin n) : F (fun x => (e x).1) v ≃ Fin (d v) where
  toFun x := Fin.cast (congrArg d x.property) (e x.val).2
  invFun j := ⟨e.symm ⟨v,j⟩, by simp⟩
  left_inv := by
    rintro ⟨x,h⟩
    apply Subtype.ext
    apply e.injective
    simp only [Equiv.apply_symm_apply]
    cases h
    rfl
  right_inv := by
    intro j
    apply Fin.ext
    exact congrArg (fun z : Stub d => z.2.val) (e.apply_symm_apply ⟨v,j⟩)
private def assemble {P : Type} {n : ℕ} {d : Fin n → ℕ} (f : P → Fin n) (t : ∀ v, F f v ≃ Fin (d v)) : P ≃ Stub d :=
  (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight t)
private theorem countP {P : Type} [Fintype P] {n : ℕ} (d : Fin n → ℕ) (ok : (P → Fin n) → Prop) (h : Fintype.card P = ∑ v, d v) :
    probability d ok = (words d ok * ∏ v, (d v).factorial : ℕ) / ((Fintype.card P).factorial : ℚ) := by
  classical
  let W := {f : P → Fin n // ok f ∧ ∀ v, Nat.card (F f v) = d v}
  let E : {e : P ≃ Stub d // ok (fun x => (e x).1)} ≃ ((w : W) × (∀ v, F w.val v ≃ Fin (d v))) := {
    toFun := fun e => ⟨⟨_, e.2, fun v => by simpa using Nat.card_congr (localE e.1 v)⟩, localE e.1⟩
    invFun := fun ⟨w,t⟩ => ⟨assemble w.val t, w.property.1⟩
    left_inv := by
      intro e
      apply Subtype.ext
      apply Equiv.ext
      intro x
      rfl
    right_inv := by
      rintro ⟨⟨f,hf⟩,t⟩
      apply Sigma.ext
      · rfl
      · apply heq_of_eq
        funext v
        apply Equiv.ext
        rintro ⟨x,hx⟩
        change f x = v at hx
        subst v
        rfl }
  letI : Fintype W := Fintype.ofFinite W
  have hc := Nat.card_congr E
  have hh : Nat.card ((w : W) × (∀ v, F w.val v ≃ Fin (d v))) = Nat.card W * ∏ v, (d v).factorial := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_pi]
    have hw (w : W) (v : Fin n) : Fintype.card (F w.val v ≃ Fin (d v)) = (d v).factorial := by
      have hv : Fintype.card (F w.val v) = d v := by simpa only [Nat.card_eq_fintype_card] using w.property.2 v
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simpa using hv)), hv]
    simp [hw]
  have hd : Fintype.card P = Fintype.card (Stub d) := by simpa [Stub, Fintype.card_sigma] using h
  unfold probability
  rw [hc, hh, Nat.card_eq_fintype_card (α := P ≃ Stub d), Fintype.card_equiv (Fintype.equivOfCardEq hd)]
  rfl
theorem OMA.solution : type_of% @OMA.S_mo_360848.main := by
  constructor
  · intro n m d _ h
    simpa [Fintype.card_prod, mul_comm] using countP d (@SimpleWord m n) (by simpa [mul_comm] using h.symm)
  · intro a b l r h
    simpa [Stub, Fintype.card_sigma] using countP r (@BipWord a b l) (by simpa [Stub, Fintype.card_sigma] using h)
