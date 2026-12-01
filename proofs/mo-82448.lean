import OMAStatements.S_mo_82448
import Mathlib
open OMA.S_mo_82448 MvPolynomial
private theorem refl_eval (a : Fin 2 → ℂ) (p : MvPolynomial (Fin 2) ℂ) : eval a (eval₂ C (fun i => -X i) p) = eval (fun i => -a i) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [eval₂_add, hp, hq]
  | mul_X p i hp => simp [eval₂_mul, hp]
theorem OMA.solution : type_of% @OMA.S_mo_82448.main := by
  constructor
  · intro s t hs ht
    dsimp [param]
    field_simp
    ring
  intro p hp
  let q := eval₂ C (fun i : Fin 2 => -X i) p
  have hq : q ≠ 0 := by
    intro h
    apply hp
    apply MvPolynomial.funext
    intro a
    have H := congrArg (eval (fun i => -a i)) h
    simpa [q, refl_eval] using H
  have hprod : p*q*X 0*X 1 ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hp hq) (X_ne_zero _)) (X_ne_zero _)
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → ℂ, eval a (p*q*X 0*X 1) ≠ 0 := by
    by_contra! h
    exact hprod (MvPolynomial.funext (by simpa using h))
  simp only [map_mul, eval_X, q, refl_eval, mul_ne_zero_iff] at ha
  have A : ![a 0,a 1] = a := by funext i; fin_cases i <;> rfl
  have B : ![-a 0,-a 1] = fun i => -a i := by funext i; fin_cases i <;> rfl
  refine ⟨a 0,a 1,-a 0,-a 1,ha.1.2,ha.2,neg_ne_zero.mpr ha.1.2,neg_ne_zero.mpr ha.2, A ▸ ha.1.1.1, B ▸ ha.1.1.2, ?_, ?_⟩
  · intro h
    have H := congrArg Prod.fst h
    change a 0 = -a 0 at H
    exact ha.1.2 (by linear_combination H / 2)
  · simp [param]
