import OMAStatements.S_mo_112289
import Mathlib

open Matrix Complex

namespace OMA

lemma mono2 (M : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ) (σ : Equiv.Perm (Fin 2))
    (h : M = diagonal d * σ.permMatrix ℂ) :
    (M 0 1 = 0 ∧ M 1 0 = 0) ∨ (M 0 0 = 0 ∧ M 1 1 = 0) := by
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    have key : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1 := by decide
    exact key σ
  rcases hσ with rfl | rfl
  · left; subst h; simp [Equiv.Perm.permMatrix, Matrix.mul_apply]
  · right; subst h; simp [Equiv.Perm.permMatrix, Matrix.mul_apply, Equiv.swap_apply_def]

def A0 : Matrix (Fin 2) (Fin 2) ℂ := !![I, 0; 0, -I]
def A1 : Matrix (Fin 2) (Fin 2) ℂ := !![-I, 1; 0, I]

lemma A0sq : A0 ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A0, sq, Matrix.mul_apply, Fin.sum_univ_two]

lemma A1sq : A1 ^ 2 = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A1, sq, Matrix.mul_apply, Fin.sum_univ_two]

lemma U_eq : A0 * A1 = !![1, I; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [A0, A1, Matrix.mul_apply, Fin.sum_univ_two]

def P1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 2 * I]
noncomputable def Q1 : Matrix (Fin 2) (Fin 2) ℂ := !![1, I / 2; 0, -I / 2]

lemma PQ : P1 * Q1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, Q1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq]

lemma QAP : Q1 * A1 * P1 = !![-I, 0; 0, I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, Q1, A1, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [I_sq] <;> ring


lemma P1det : IsUnit P1.det := by
  rw [isUnit_iff_ne_zero]; simp [P1, Matrix.det_fin_two]

lemma P1inv : P1⁻¹ = Q1 := Matrix.inv_eq_right_inv PQ

lemma Kzero (N : Matrix (Fin 2) (Fin 2) ℂ) (hKK : (N - 1) * (N - 1) = 0)
    (hc : (N 0 1 = 0 ∧ N 1 0 = 0) ∨ (N 0 0 = 0 ∧ N 1 1 = 0)) : N - 1 = 0 := by
  have e : ∀ i j, ((N - 1) * (N - 1)) i j = 0 := fun i j => by rw [hKK]; rfl
  have e00 := e 0 0; have e01 := e 0 1; have e11 := e 1 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply] at e00 e01 e11
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at e00 e11
    simp at e00 e11
    have a : N 0 0 = 1 := by linear_combination e00
    have b : N 1 1 = 1 := by linear_combination e11
    ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, h1, h2]
  · simp only [h1, h2] at e00 e01
    have x : N 0 1 = 0 := by linear_combination (-1/2 : ℂ) * e01
    rw [x] at e00
    norm_num at e00

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_112289.main) := by
  intro h
  have hsq : ∀ i, (![A0, A1] i) ^ 2 = -1 := by
    intro i; fin_cases i
    · simpa using A0sq
    · simpa using A1sq
  have hdiag : ∀ i, OMA.S_mo_112289.IsDiagonalizable (![A0, A1] i) := by
    intro i; fin_cases i
    · refine ⟨1, by simp, ?_⟩
      simp only [inv_one, Matrix.one_mul, Matrix.mul_one]
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A0]
    · refine ⟨P1, P1det, ?_⟩
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [P1inv, QAP]
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨C, hC, hM⟩ := h 2 (Fin 2) ![A0, A1] hdiag ⟨fun _ => 2, fun _ => by norm_num,
    fun i => by
      show OMA.S_mo_112289.IsDiagonalizable ((![A0, A1] i) ^ 2)
      rw [hsq]
      exact ⟨1, by simp, by simpa using (Matrix.isDiag_one).neg⟩,
    fun i j => by
      show (![A0, A1] i) ^ 2 * (![A0, A1] j) ^ 2 = (![A0, A1] j) ^ 2 * (![A0, A1] i) ^ 2
      rw [hsq, hsq]⟩
  obtain ⟨d0, s0, h0⟩ := hM 0
  obtain ⟨d1, s1, h1⟩ := hM 1
  simp only [Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one] at h0 h1
  have c0 := mono2 _ d0 s0 h0
  have c1 := mono2 _ d1 s1 h1
  have hCC : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC
  have hCC' : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC
  set M0 := C⁻¹ * A0 * C with hM0
  set M1 := C⁻¹ * A1 * C with hM1
  have hK : M0 * M1 - 1 = C⁻¹ * (A0 * A1 - 1) * C := by
    have : M0 * M1 = C⁻¹ * (A0 * A1) * C := by
      rw [hM0, hM1]
      calc C⁻¹ * A0 * C * (C⁻¹ * A1 * C) = C⁻¹ * A0 * (C * C⁻¹) * A1 * C := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hCC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hCC']
  have hX : (A0 * A1 - 1) * (A0 * A1 - 1) = 0 := by
    rw [U_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hKK : (M0 * M1 - 1) * (M0 * M1 - 1) = 0 := by
    rw [hK]
    calc C⁻¹ * (A0 * A1 - 1) * C * (C⁻¹ * (A0 * A1 - 1) * C)
        = C⁻¹ * (A0 * A1 - 1) * (C * C⁻¹) * (A0 * A1 - 1) * C := by simp only [Matrix.mul_assoc]
      _ = C⁻¹ * ((A0 * A1 - 1) * (A0 * A1 - 1)) * C := by
          rw [hCC, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hX]; simp
  have hN : ∀ i j, (M0 * M1) i j = M0 i 0 * M1 0 j + M0 i 1 * M1 1 j := by
    intro i j; simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hc : ((M0 * M1) 0 1 = 0 ∧ (M0 * M1) 1 0 = 0) ∨ ((M0 * M1) 0 0 = 0 ∧ (M0 * M1) 1 1 = 0) := by
    rw [hN, hN, hN, hN]
    rcases c0 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases c1 with ⟨c, e⟩ | ⟨c, e⟩
    · left; simp [a, b, c, e]
    · right; simp [a, b, c, e]
    · right; simp [a, b, c, e]
    · left; simp [a, b, c, e]
  have hz := Kzero _ hKK hc
  rw [hK] at hz
  have : A0 * A1 - 1 = 0 := by
    calc A0 * A1 - 1 = C * (C⁻¹ * (A0 * A1 - 1) * C) * C⁻¹ := by
          simp only [← Matrix.mul_assoc, hCC, Matrix.one_mul]
          rw [Matrix.mul_assoc, hCC, Matrix.mul_one]
      _ = 0 := by rw [hz]; simp
  have h01 := congrFun (congrFun this 0) 1
  rw [U_eq] at h01
  simp at h01
