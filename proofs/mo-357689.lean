import OMAStatements.S_mo_357689
import Mathlib
open MvPolynomial OMA.S_mo_357689
private theorem square_zero (P : MvPolynomial (Fin 1) (ZMod 2)) : pderiv 0 (pderiv 0 P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have h2 : (2 : MvPolynomial (Fin 1) (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
    simp [Derivation.leibniz, hp, ← two_mul, h2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_357689.main) := by
  intro h
  obtain ⟨d, hd⟩ := h (ZMod 2) 1 1 (by decide) (by decide) (fun _ _ => 2)
  obtain ⟨P, _, hP⟩ := (hd (fun _ _ => 0) (fun _ _ _ => Subsingleton.elim _ _)).1 (fun _ => 1)
  have hv := hP 0
  change eval _ (pderiv 0 (pderiv 0 P)) = 1 at hv
  simp [square_zero] at hv
