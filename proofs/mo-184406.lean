import OMAStatements.S_mo_184406
import Mathlib
open Matrix OMA.S_mo_184406
private lemma diagReal {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (h : A.IsHermitian) :
    ∃ U : Matrix n n ℝ, U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      ∀ i j, i ≠ j → (U.transpose * A * U) i j = 0 := by
  let V := h.eigenvectorUnitary
  refine ⟨V.val, V.prop.1, V.prop.2, ?_⟩
  intro i j hij
  have e := h.conjStarAlgAut_star_eigenvectorUnitary
  change V.val.transpose * A * V.val = _ at e
  rw [e]
  simp [diagonal, hij]
private lemma equivSym {n : Type} [Fintype n] (U : Matrix n n ℝ) (Q : Matrix n n ℂ) :
    symRe ((U.map Complex.ofReal).transpose * Q * U.map Complex.ofReal) =
      U.transpose * symRe Q * U := by
  have h : (((U.map Complex.ofReal).transpose * Q * U.map Complex.ofReal).map Complex.re) = U.transpose * Q.map Complex.re * U := by
    ext i j
    simp [Matrix.mul_apply, Complex.mul_re, Finset.sum_mul]
  unfold symRe
  rw [h]
  simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
private lemma base (p q : ℕ) (Q : Matrix (Idx p q) (Idx p q) ℂ) (hQ : Q.transpose * Q = 1) :
    ∃ (T : Matrix (Idx p q) (Idx p q) ℝ) (S : Matrix (Idx p q) (Idx p q) ℂ),
    T.transpose * T = 1 ∧ T.transpose * signature p q * T = signature p q ∧
    S.transpose * S = 1 ∧ Q = (T.map Complex.ofReal).transpose * S * T.map Complex.ofReal ∧
    (∀ i j : Fin p, i ≠ j → symRe S (.inl i) (.inl j) = 0) ∧
    (∀ i j : Fin q, i ≠ j → symRe S (.inr i) (.inr j) = 0) := by
  let A := symRe Q
  have hs : A.transpose = A := by simp [A, symRe, Matrix.transpose_add, add_comm]
  obtain ⟨U, hU, hU', dU⟩ := diagReal A.toBlocks₁₁ (by ext i j; exact congrFun (congrFun hs (.inl i)) (.inl j))
  obtain ⟨V, hV, hV', dV⟩ := diagReal A.toBlocks₂₂ (by ext i j; exact congrFun (congrFun hs (.inr i)) (.inr j))
  let W := fromBlocks U 0 0 V
  have hW : W.transpose * W = 1 := by simp [W, Matrix.fromBlocks_transpose, fromBlocks_multiply, hU, hV]
  have hW' : W * W.transpose = 1 := by simp [W, Matrix.fromBlocks_transpose, fromBlocks_multiply, hU', hV']
  let C := W.map Complex.ofReal
  let f := Complex.ofRealHom.mapMatrix (m := Idx p q)
  have hC : C * C.transpose = 1 := by
    change f W * f W.transpose = 1
    rw [← map_mul, hW', map_one]
  have hC' : C.transpose * C = 1 := by
    change f W.transpose * f W = 1
    rw [← map_mul, hW, map_one]
  refine ⟨W.transpose, C.transpose * Q * C, by simpa using hW', ?_, ?_, ?_, ?_, ?_⟩
  · have e : signature p q = fromBlocks 1 0 0 (-1) := by
      ext (i|i) (j|j) <;> simp [signature, diagonal, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij]
    simp [e, W, Matrix.fromBlocks_transpose, fromBlocks_multiply, hU', hV']
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      _ = C.transpose * (Q.transpose * (C * C.transpose) * Q) * C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC, mul_one, hQ, mul_one, hC']
  · change Q = C.transpose.transpose * (C.transpose * Q * C) * C.transpose
    rw [Matrix.transpose_transpose]
    calc
      Q = (C * C.transpose) * Q * (C * C.transpose) := by rw [hC, one_mul, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  all_goals
    intro i j hij
    rw [show symRe (C.transpose * Q * C) = W.transpose * A * W from equivSym W Q]
    rw [← Matrix.fromBlocks_toBlocks A]
    simp [W, Matrix.fromBlocks_transpose, fromBlocks_multiply, dU, dV, hij]
private lemma negHalf {z : ℂ} (h : ¬ positiveHalf z) : positiveHalf (-z) := by
  simp only [positiveHalf, Complex.neg_re, Complex.neg_im] at *
  rcases lt_trichotomy z.re 0 with h' | h' | h'
  · left; linarith
  · have hn : ¬ 0 ≤ z.im := fun a => h (Or.inr ⟨h', a⟩)
    exact Or.inr ⟨by linarith, by linarith⟩
  · exact False.elim (h (Or.inl h'))
set_option maxHeartbeats 1600000 in
theorem OMA.solution : type_of% @OMA.S_mo_184406.main := by
  classical
  intro p q _ Q k hQ
  obtain ⟨T,S,ht,hj,hs,he,hl,hr⟩ := base p q Q hQ
  let d : Idx p q → ℝ := fun j => if j = k ∨ positiveHalf (S k j) then 1 else -1
  let D := diagonal d
  let f := Complex.ofRealHom.mapMatrix (m := Idx p q)
  let C := f D
  have hd (i) : d i * d i = 1 := by simp only [d]; split <;> norm_num
  have hD : D * D = 1 := by simp [D, diagonal_mul_diagonal, hd]
  have hDt : D.transpose = D := diagonal_transpose _
  have hCt : C.transpose = C := by change f D.transpose = f D; rw [hDt]
  have hC : C * C = 1 := by change f D * f D = 1; rw [← map_mul, hD, map_one]
  have hJ : D * signature p q * D = signature p q := by
    unfold signature
    simp only [D, diagonal_mul_diagonal]
    congr 1; funext i; rw [mul_right_comm, hd, one_mul]
  have e := equivSym D S
  change symRe (C.transpose * S * C) = _ at e
  rw [hCt, hDt] at e
  have ee (i j) : symRe (C * S * C) i j = d i * symRe S i j * d j := by
    rw [e]; exact (Matrix.mul_diagonal d (D * symRe S) i j).trans (by rw [show (D * symRe S) i j = _ from Matrix.diagonal_mul d (symRe S) i j])
  refine ⟨D * T, C * S * C, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hDt]; calc
      _ = T.transpose * (D * D) * T := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hD, mul_one, ht]
  · rw [Matrix.transpose_mul, hDt]; calc
      _ = T.transpose * (D * signature p q * D) * T := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hJ, hj]
  · simp only [Matrix.transpose_mul, hCt]; calc
      _ = C * (S.transpose * (C * C) * S) * C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hC, mul_one, hs, mul_one, hC]
  · change Q = (f (D * T)).transpose * (C * S * C) * f (D * T)
    rw [map_mul, Matrix.transpose_mul]; change Q = ((f T).transpose * C.transpose) * _ * (C * f T)
    rw [hCt]; calc
      Q = (f T).transpose * S * f T := he
      _ = (f T).transpose * (C * C) * S * (C * C) * f T := by rw [hC, mul_one, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro i j hij; rw [ee, hl i j hij, mul_zero, zero_mul]
  · intro i j hij; rw [ee, hr i j hij, mul_zero, zero_mul]
  · intro j hjk
    have eC : C = diagonal (fun i => (d i : ℂ)) := Matrix.diagonal_map Complex.ofReal_zero
    rw [eC, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : positiveHalf (S k j)
    · simpa [d, h] using h
    · simpa [d, hjk, h] using negHalf h
