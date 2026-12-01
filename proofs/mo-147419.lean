import OMAStatements.S_mo_147419
import Mathlib
open MeasureTheory Matrix OMA.S_mo_147419
open scoped BigOperators ComplexConjugate
private def mon {A : Type} [DecidableEq A] [Fintype A] (n : ℕ) (p : Paths A n) (j : A) (z : A → ℂ) := ∏ a, conj (z a) ^ count true n p j a * z a ^ count false n p j a
private theorem expand {A : Type} [DecidableEq A] [Fintype A] (T : A → A → ℂ) (z : A → ℂ) (n : ℕ) (i j : A) : ((diagonal (fun a => conj (z a)) * of T * diagonal z)^n) i j = ∑ p : Paths A n, weight T i n p j * mon n p j z := by
  induction n generalizing j with
  | zero =>
    letI : Unique (Paths A 0) := inferInstanceAs (Unique PUnit)
    rw [Fintype.sum_unique]
    simp [weight, mon, count, Matrix.one_apply]
  | succ n ih =>
    change _ = ∑ p : Paths A n × A, _
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    simp only [mon, count, if_true, Bool.false_eq_true, if_false, pow_add, weight, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    have hh : ∀ a : A, conj (z a) ^ count true n p k a * conj (z a) ^ (if a=k then 1 else 0) * (z a ^ count false n p k a * z a ^ (if a=j then 1 else 0)) = (conj (z a) ^ count true n p k a * z a ^ count false n p k a) * (if a=k then conj (z a) else 1) * (if a=j then z a else 1) := by intro a; split_ifs <;> simp_all <;> ring
    simp_rw [hh, Finset.prod_mul_distrib]
    simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_147419.main := by
  intro d hd eig v hv μ hμ hm n i j
  simp_rw [expand]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p _
    rw [integral_const_mul]
    simp only [mon]
    rw [integral_fintype_prod_eq_prod (fun (a : I d) (z : ℂ) => conj z ^ count true n p j a * z ^ count false n p j a)]
    apply congrArg (_ * ·)
    apply Finset.prod_congr rfl
    intro a _
    exact (hm _ _).2
  · intro p _
    apply Integrable.const_mul
    exact Integrable.fintype_prod (fun a => (hm (count true n p j a) (count false n p j a)).1)
