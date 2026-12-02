import OMAStatements.S_mo_163354
import Mathlib

namespace W254A
open Polynomial

noncomputable def Mm : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ where
  val := !![X, 1; 1, 0]
  inv := !![0, 1; 1, -X]
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma Mm_sub : ((Mm : Matrix (Fin 2) (Fin 2) ℝ[X]) - ((Mm⁻¹ : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X])) = (X : ℝ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Mm]

noncomputable def rho (n : ℕ) : OMA.S_mo_163354.B n →* (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ :=
  PresentedGroup.toGroup (f := fun _ => Mm) (by
    intro r hr
    obtain ⟨i, j, h⟩ := hr
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)

noncomputable def ff (n : ℕ) (c : ℝ[X]) (g : OMA.S_mo_163354.B n) : ℝ[X] :=
  (((rho n g : (Matrix (Fin 2) (Fin 2) ℝ[X])ˣ) : Matrix (Fin 2) (Fin 2) ℝ[X]) * !![1, 0; c, 0]) 0 0

lemma ff_one (n : ℕ) (c : ℝ[X]) : ff n c 1 = 1 := by
  simp [ff]

lemma ff_rel (n : ℕ) (c : ℝ[X]) (u v : OMA.S_mo_163354.B n) (i : Fin (n - 1)) :
    ff n c (u * OMA.S_mo_163354.σ i * v) - ff n c (u * (OMA.S_mo_163354.σ i)⁻¹ * v) = X * ff n c (u * v) := by
  have hs : rho n (OMA.S_mo_163354.σ i) = Mm := by
    simp [rho, OMA.S_mo_163354.σ]
  simp only [ff, map_mul, map_inv, hs, Units.val_mul]
  rw [← Matrix.sub_apply, ← Matrix.sub_mul, ← Matrix.sub_mul, ← mul_sub, Mm_sub]
  simp [Matrix.mul_assoc]

lemma ff_sigma (n : ℕ) (c : ℝ[X]) (i : Fin (n - 1)) : ff n c (OMA.S_mo_163354.σ i) = X + c := by
  have hs : rho n (OMA.S_mo_163354.σ i) = Mm := by
    simp [rho, OMA.S_mo_163354.σ]
  simp [ff, hs, Mm, Matrix.mul_apply, Fin.sum_univ_two]

end W254A

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163354.main) := by
  rintro ⟨n, hn, h | h⟩
  · obtain ⟨f, ⟨h1, hf⟩, _⟩ := h
    have := hf 1 1 ⟨0, by omega⟩
    simp only [mul_one, h1] at this
    have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 0) this
    simp at h2
  · obtain ⟨f, _, huniq⟩ := h
    have e0 := huniq (W254A.ff n 0) ⟨W254A.ff_one n 0, W254A.ff_rel n 0⟩
    have e1 := huniq (W254A.ff n 1) ⟨W254A.ff_one n 1, W254A.ff_rel n 1⟩
    have := congrFun (e0.trans e1.symm) (OMA.S_mo_163354.σ ⟨0, by omega⟩)
    rw [W254A.ff_sigma, W254A.ff_sigma] at this
    have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 0) this
    simp at h2
