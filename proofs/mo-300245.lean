import OMAStatements.S_mo_300245
import Mathlib

namespace CuspExample
open Polynomial
noncomputable section
private def A : Subring (Polynomial ℚ) where
  carrier := {p | p.coeff 1 = 0}
  zero_mem' := by simp
  one_mem' := by change (1 : Polynomial ℚ).coeff 1 = 0; simp [Polynomial.coeff_one]
  add_mem' := by intro p q hp hq; change (p+q).coeff 1 = 0; simp_all
  neg_mem' := by intro p hp; change (-p).coeff 1 = 0; simp_all
  mul_mem' := by
    intro p q hp hq
    change p.coeff 1 = 0 at hp
    change q.coeff 1 = 0 at hq
    change (p*q).coeff 1 = 0
    rw [Polynomial.coeff_mul, show 1 = 0 + 1 by omega, Finset.Nat.sum_antidiagonal_succ]
    simp [hp,hq]

private abbrev D := MvPolynomial ℕ A
private abbrev K := FractionRing D
private def a : A := ⟨X^2, by change (X^2 : Polynomial ℚ).coeff 1 = 0; simp [coeff_X_pow]⟩
private def b : A := ⟨X^3, by change (X^3 : Polynomial ℚ).coeff 1 = 0; simp [coeff_X_pow]⟩

private theorem bad : ¬ IsIntegrallyClosed D := by
  intro h
  let f := algebraMap D K
  let c : A →+* D := MvPolynomial.C
  have ha : a ≠ 0 := by
    intro hh
    have hz := congrArg Subtype.val hh
    change (X : Polynomial ℚ)^2 = 0 at hz
    exact (pow_ne_zero _ X_ne_zero) hz
  have hfa : f (c a) ≠ 0 := by
    intro hh
    apply ha
    apply MvPolynomial.C_injective ℕ A
    apply IsFractionRing.injective D K
    simpa [c,f] using hh
  have hab : b^2 = a^3 := by
    apply Subtype.ext
    change ((X : Polynomial ℚ)^3)^2 = (X^2)^3
    ring
  have heq : (f (c b) / f (c a))^2 = f (c a) := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hfa)]
    calc
      f (c b)^2 = f (c (b^2)) := by simp
      _ = f (c (a^3)) := by rw [hab]
      _ = _ := by simp; ring
  have hi : IsIntegral D ((f (c b) / f (c a))^2) := by rw [heq]; exact isIntegral_algebraMap
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0 < 2) hi
  have hmul : y * c a = c b := by
    apply IsFractionRing.injective D K
    rw [map_mul]
    exact (eq_div_iff hfa).mp hy
  let ev := MvPolynomial.eval (fun _ : ℕ => (0:A))
  have hy' : ev y * a = b := by simpa [ev,c] using congrArg ev hmul
  have hp := congrArg Subtype.val hy'
  change (ev y).val * X^2 = (X : Polynomial ℚ)^3 at hp
  have hv : (ev y).val = X := mul_right_cancel₀ (pow_ne_zero 2 X_ne_zero) (by simpa [pow_succ, mul_comm] using hp)
  have hz := (ev y).property
  change (ev y).val.coeff 1 = 0 at hz
  simp [hv] at hz
end
end CuspExample

open CuspExample in
theorem OMA.solution : type_of% @OMA.S_mo_300245.main := by
  refine ⟨D, inferInstance, inferInstance, bad, ⟨?_⟩⟩
  exact ((MvPolynomial.renameEquiv A (Denumerable.eqv (Option ℕ)).symm).trans
    (MvPolynomial.optionEquivLeft A ℕ)).toRingEquiv
