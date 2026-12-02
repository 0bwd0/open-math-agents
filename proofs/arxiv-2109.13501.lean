import OMAStatements.S_arxiv_2109_13501
import Mathlib

open OMA.S_arxiv_2109_13501 in
theorem OMA.S281_stepT {n : ℕ} (i j : Fin n) (x : Fin n → R) : onCoordinates (.conj i j true) x =
    fun k => if k = i then LaurentPolynomial.T 1 * x i + (1 - LaurentPolynomial.T 1) * x j
      else x k := rfl

open OMA.S_arxiv_2109_13501 in
theorem OMA.S281_stepF {n : ℕ} (i j : Fin n) (x : Fin n → R) : onCoordinates (.conj i j false) x =
    fun k => if k = i then LaurentPolynomial.T (-1) * x i + (1 - LaurentPolynomial.T (-1)) * x j
      else x k := rfl

theorem OMA.S281_hts :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

open OMA.S_arxiv_2109_13501 in
theorem OMA.S281_free {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (FreeGroup.of b)⁻¹ * FreeGroup.of a * FreeGroup.of b ≠ FreeGroup.of a := by
  intro h2
  have h3 := congrArg (fun w => FreeGroup.lift (fun i : Fin n =>
    if i = a then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2) w (0 : Fin 3)) h2
  simp [hab.symm] at h3
  revert h3
  decide

open OMA.S_arxiv_2109_13501 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13501.main := by
  have hts := OMA.S281_hts
  constructor
  · intro h
    have := h [.conj 1 0 true, .conj 2 0 true, .conj 0 1 false, .conj 2 1 false] [] (by
      intro x i j
      rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil,
        OMA.S281_stepT, OMA.S281_stepT, OMA.S281_stepF, OMA.S281_stepF]
      fin_cases i <;> fin_cases j <;>
        simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] <;>
        generalize (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) = t at hts ⊢ <;>
        generalize (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) = s at hts ⊢ <;>
        first
        | ring1
        | linear_combination (t*s+1)*(x 0 - x 1)^2*hts
        | linear_combination (t*s+1)*(x 0 - x 2)^2*hts
        | linear_combination (t*s+1)*(x 1 - x 2)^2*hts)
    have h2 := congrFun this 0
    simp [List.foldr, OMA.S_arxiv_2109_13501.onBasis] at h2
    exact OMA.S281_free 0 1 (by decide) h2
  · intro h
    have := h [.conj 1 0 true, .conj 2 0 true, .conj 3 0 true, .conj 0 1 false, .conj 2 1 false,
        .conj 3 1 false] [] (by
      intro x i j
      rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons,
        List.foldr_cons, List.foldr_nil, OMA.S281_stepT, OMA.S281_stepT, OMA.S281_stepT,
        OMA.S281_stepF, OMA.S281_stepF, OMA.S281_stepF]
      fin_cases i <;> fin_cases j <;>
        simp only [↓reduceIte, Fin.isValue, Fin.reduceEq, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] <;>
        generalize (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) = t at hts ⊢ <;>
        generalize (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) = s at hts ⊢ <;>
        first
        | ring1
        | linear_combination (t*s+1)*(x 0 - x 1)^2*hts
        | linear_combination (t*s+1)*(x 0 - x 2)^2*hts
        | linear_combination (t*s+1)*(x 0 - x 3)^2*hts
        | linear_combination (t*s+1)*(x 1 - x 2)^2*hts
        | linear_combination (t*s+1)*(x 1 - x 3)^2*hts
        | linear_combination (t*s+1)*(x 2 - x 3)^2*hts)
    have h2 := congrFun this 0
    simp [List.foldr, OMA.S_arxiv_2109_13501.onBasis] at h2
    exact OMA.S281_free 0 1 (by decide) h2
