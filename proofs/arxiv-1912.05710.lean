import OMAStatements.S_arxiv_1912_05710
import Mathlib

theorem OMA.W299.key1912 {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℚ)
    (d : Fin n → ℚ)
    (hA : (A * Matrix.diagonal d).IsSymm) (hB : (B * Matrix.diagonal d).IsSymm) (z : ℚ) :
    OMA.S_arxiv_1912_05710.normalized A z * Matrix.diagonal d *
        (OMA.S_arxiv_1912_05710.normalized B z).transpose -
      OMA.S_arxiv_1912_05710.normalized B z * Matrix.diagonal d *
        (OMA.S_arxiv_1912_05710.normalized A z).transpose =
      (A * B - B * A) * Matrix.diagonal d := by
  have hDA : Matrix.diagonal d * A.transpose = A * Matrix.diagonal d := by
    have h := hA.eq
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose] at h
    exact h
  have hDB : Matrix.diagonal d * B.transpose = B * Matrix.diagonal d := by
    have h := hB.eq
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose] at h
    exact h
  have hN : ∀ M : Matrix (Fin n) (Fin n) ℚ, OMA.S_arxiv_1912_05710.normalized M z =
      (z + z⁻¹ - 2) • (1 : Matrix (Fin n) (Fin n) ℚ) + M := by
    intro M
    unfold OMA.S_arxiv_1912_05710.normalized OMA.S_arxiv_1912_05710.interior
    rw [sub_smul]
    abel
  rw [hN A, hN B]
  set t := z + z⁻¹ - 2
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
  rw [Matrix.mul_assoc _ _ (t • 1 + B.transpose), Matrix.mul_assoc _ _ (t • 1 + A.transpose)]
  simp only [Matrix.mul_add]
  rw [hDA, hDB]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.sub_mul, Matrix.mul_assoc, smul_add]
  abel

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_05710.main := by
  intro n A B d hd hA hB
  have key := OMA.W299.key1912 A B d hA hB
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have h := key 1
    rw [h1 1 one_ne_zero, sub_self] at h
    have h' : A * B - B * A = 0 := by
      ext i j
      have := congrFun (congrFun h i) j
      rw [Matrix.mul_diagonal] at this
      simp only [Matrix.zero_apply] at this ⊢
      rcases mul_eq_zero.mp this.symm with h0 | h0
      · exact h0
      · exact absurd h0 (hd j).ne'
    exact sub_eq_zero.mp h'
  · rintro ⟨h1, h2⟩
    refine ⟨fun z _ => ?_, h2⟩
    have h := key z
    rw [h1, sub_self, Matrix.zero_mul] at h
    exact sub_eq_zero.mp h
