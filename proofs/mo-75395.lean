import OMAStatements.S_mo_75395
import Mathlib

open OMA.S_mo_75395

theorem OMA.solution : type_of% @OMA.S_mo_75395.main := by
  classical
  intro r d hr hd φ hinj
  let f : Shortest φ → (Fin r → ZMod 3) := fun x i => (x.val i : ZMod 3)
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    by_contra hne
    have hdiv : ∀ i, (3 : ℤ) ∣ y.val i - x.val i := fun i =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub (x.val i) (y.val i) 3).mp (congrFun he i)
    choose w hw using hdiv
    have heq : y.val - x.val = (3 : ℤ) • w := by
      funext i
      change y.val i - x.val i = (3 : ℤ) • w i
      simpa [zsmul_eq_mul] using hw i
    have hn : w ≠ 0 := by
      intro hh
      rw [hh, smul_zero, sub_eq_zero] at heq
      exact hne heq.symm
    have hpos : 0 < ‖φ x.val‖ := norm_pos_iff.mpr (fun hh => x.property.1 (hinj (hh.trans φ.map_zero.symm)))
    have hlow := x.property.2 w hn
    have hup := y.property.2 x.val x.property.1
    have h := norm_sub_le (φ y.val) (φ x.val)
    rw [← map_sub, heq, map_zsmul, norm_zsmul ℝ] at h
    norm_num at h
    linarith
  refine ⟨Finite.of_injective f hf, ?_⟩
  have h := Nat.card_le_card_of_injective f hf
  simpa [Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card] using h
