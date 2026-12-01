import OMAStatements.S_mo_383132
import Mathlib

open Matrix OMA.S_mo_383132

theorem OMA.solution : type_of% @OMA.S_mo_383132.main := by
  classical
  intro n _ A h g
  dsimp only
  let x := h.isHermitian.eigenvalues
  let y := pooled g x
  let u := h.isHermitian.eigenvectorUnitary
  let U := u.val
  let f := Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) u
  have hf (D) : f D = U * D * Uᴴ := Unitary.conjStarAlgAut_apply u D
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self u
  have hU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self u
  have ha : A = f (diagonal x) := h.isHermitian.spectral_theorem
  have hy (i) : 0 < y i := by
    let s := Finset.univ.filter (fun j => g j = g i)
    have hs : s.Nonempty := ⟨i, by simp [s]⟩
    change 0 < (∑ j ∈ s, x j) / (s.card : ℝ)
    exact div_pos (Finset.sum_pos (fun j _ => h.eigenvalues_pos j) hs) (by exact_mod_cast hs.card_pos)
  refine ⟨f (diagonal y), ?_, hf _, ?_, ?_⟩
  · rw [hf]
    apply (PosDef.diagonal hy).mul_mul_conjTranspose_same
    intro v w hv
    have he := congrArg (fun t => t ᵥ* Uᴴ) hv
    simpa only [vecMul_vecMul, hU', vecMul_one] using he
  · intro i j hij
    simp only [pooled, hij]
  · change ((A - f (diagonal y)) * (A - f (diagonal y))).trace = ∑ i, (x i - y i)^2
    rw [ha, ← map_sub, ← map_mul, hf, Matrix.trace_mul_cycle, hU, one_mul, Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [pow_two]
