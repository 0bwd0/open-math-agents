import OMAStatements.S_arxiv_1906_02623
import Mathlib

/-- The shifted binomial matrix `C(i + r + j, i + r)`. -/
def OMA.G1906 (r n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (((i : ℕ) + r + (j : ℕ)).choose ((i : ℕ) + r) : ℤ)

theorem OMA.detG1906 : ∀ (n r : ℕ), (OMA.G1906 r n).det = 1 := by
  intro n
  induction n with
  | zero =>
    intro r
    simp
  | succ n ih =>
    intro r
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
        B = Matrix.of (Fin.cases (fun j => OMA.G1906 r (n + 1) 0 j)
          (fun i j => OMA.G1906 r (n + 1) i.succ j - OMA.G1906 r (n + 1) i.castSucc j)) :=
      ⟨_, rfl⟩
    have h0 : ∀ j, B 0 j = OMA.G1906 r (n + 1) 0 j := by
      intro j
      rw [hB]
      rfl
    have hS : ∀ (i : Fin n) (j), B i.succ j
        = OMA.G1906 r (n + 1) i.succ j - OMA.G1906 r (n + 1) i.castSucc j := by
      intro i j
      rw [hB]
      rfl
    have hdet : (OMA.G1906 r (n + 1)).det = B.det :=
      Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) (fun j => (h0 j).symm)
        (fun i j => by
          rw [hS i j]
          ring)
    have hz : ∀ i : Fin n, B i.succ 0 = 0 := by
      intro i
      rw [hS]
      simp [OMA.G1906]
    have h00 : B 0 0 = 1 := by
      rw [h0]
      simp [OMA.G1906]
    rw [hdet, Matrix.det_succ_column_zero, Fin.sum_univ_succ,
      Finset.sum_eq_zero (fun i _ => by
        rw [hz i]
        ring), add_zero, h00]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    have hsub : B.submatrix Fin.succ Fin.succ = OMA.G1906 (r + 1) n := by
      ext i j
      rw [Matrix.submatrix_apply, hS]
      simp only [OMA.G1906, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
      have h := Nat.choose_succ_succ ((i : ℕ) + r + (j : ℕ) + 1) ((i : ℕ) + r)
      have e1 : (i : ℕ) + 1 + r + ((j : ℕ) + 1) = (i : ℕ) + r + (j : ℕ) + 1 + 1 := by ring
      have e2 : (i : ℕ) + 1 + r = (i : ℕ) + r + 1 := by ring
      have e3 : (i : ℕ) + r + ((j : ℕ) + 1) = (i : ℕ) + r + (j : ℕ) + 1 := by ring
      have e4 : (i : ℕ) + (r + 1) + (j : ℕ) = (i : ℕ) + r + (j : ℕ) + 1 := by ring
      have e5 : (i : ℕ) + (r + 1) = (i : ℕ) + r + 1 := by ring
      rw [e1, e2, e3, e4, e5, h]
      push_cast
      ring
    rw [hsub]
    exact ih (r + 1)

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  intro n _
  have h : OMA.S_arxiv_1906_02623.binomMatrix n = OMA.G1906 1 n := rfl
  rw [h]
  exact OMA.detG1906 n 1
