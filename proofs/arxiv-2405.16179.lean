import OMAStatements.S_arxiv_2405_16179
import Mathlib

namespace OMA.W277b
open OMA.S_arxiv_2405_16179 Polynomial

def cO : Cpx 4 := ![0, 0, 0, 0]
def cA : Cpx 4 := ![0, 0, 1, 0]
def cB : Cpx 4 := ![1, 0, 0, 0]
def gg : List (Edge 4) :=
  [(cA, intermediate 3), (intermediate 3, cA), (intermediate 3, cB), (cA, cO),
   (cO, intermediate 3), (cB, ![0, 1, 0, 0]), (![2, 1, 0, 0], ![3, 0, 0, 0]), (cB, cO)]
noncomputable def vv (e : Edge 4) : ℝ :=
  3 - (e.1 0 : ℝ) + 3 * e.1 1 - 2 * e.1 2 - e.1 3 + 2 * e.2 1
noncomputable def hh : Fin 4 → ℝ := ![2, 1, 1, 1]
noncomputable def dh : Fin 4 → ℝ := ![2, -1, 0, 0]

theorem det4 {R : Type*} [CommRing R] (f : Fin 4 → Fin 4 → R) :
    Matrix.det f = f 0 0 * (f 1 1 * f 2 2 * f 3 3 - f 1 1 * f 2 3 * f 3 2 - f 1 2 * f 2 1 * f 3 3 +
      f 1 2 * f 2 3 * f 3 1 + f 1 3 * f 2 1 * f 3 2 - f 1 3 * f 2 2 * f 3 1)
    - f 0 1 * (f 1 0 * f 2 2 * f 3 3 - f 1 0 * f 2 3 * f 3 2 - f 1 2 * f 2 0 * f 3 3 +
      f 1 2 * f 2 3 * f 3 0 + f 1 3 * f 2 0 * f 3 2 - f 1 3 * f 2 2 * f 3 0)
    + f 0 2 * (f 1 0 * f 2 1 * f 3 3 - f 1 0 * f 2 3 * f 3 1 - f 1 1 * f 2 0 * f 3 3 +
      f 1 1 * f 2 3 * f 3 0 + f 1 3 * f 2 0 * f 3 1 - f 1 3 * f 2 1 * f 3 0)
    - f 0 3 * (f 1 0 * f 2 1 * f 3 2 - f 1 0 * f 2 2 * f 3 1 - f 1 1 * f 2 0 * f 3 2 +
      f 1 1 * f 2 2 * f 3 0 + f 1 2 * f 2 0 * f 3 1 - f 1 2 * f 2 1 * f 3 0) := by
  rw [Matrix.det_succ_row_zero (n := 3) (f : Matrix (Fin 4) (Fin 4) R)]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

theorem char_eq (z : ℂ) : charValue gg (fun e => (vv e : ℂ)) (fun i => (hh i : ℂ)) z =
    (z ^ 2 + ((4 : ℝ) : ℂ) ^ 2) * (X ^ 2 + C 6 * X + C 6 : ℂ[X]).eval z := by
  rw [charValue, det4]
  simp [gg, vv, hh, intermediate, cO, cA, cB]
  ring

theorem coeff1 (p : ℂ[X]) : p.coeff 1 = (derivative p).eval 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp

theorem trans : (charValue gg (fun e => C (vv e : ℂ) + X * C (((0 : Edge 4 → ℝ) e : ℝ) : ℂ))
      (fun i => C (hh i : ℂ) + X * C (dh i : ℂ))
      (C (((4 : ℝ) : ℂ) * Complex.I) + X * C (4 : ℂ))).coeff 1 = 0 := by
  rw [coeff1, charValue, det4]
  simp [gg, vv, hh, dh, intermediate, cO, cA, cB, derivative_mul]
  ring_nf
  simp [Complex.I_sq]

theorem lhs : simpleHopf gg := by
  refine ⟨vv, 0, hh, dh, 4, 4, X ^ 2 + C 6 * X + C 6, ?_, ?_, ?_, ?_, by norm_num, by simp,
    char_eq, ?_, Or.inl (by simp), trans⟩
  · intro e he
    simp only [gg, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [vv, intermediate, cO, cA, cB] <;> norm_num
  · intro i
    fin_cases i <;> simp [hh]
  · intro i
    fin_cases i <;> simp [balance, gg, vv, intermediate, cO, cA, cB] <;> norm_num
  · intro i
    simp [balance]
  · intro b hb
    have h1 := congrArg Complex.im hb
    have h2 := congrArg Complex.re hb
    simp [pow_two] at h1 h2
    nlinarith

theorem not_rhs : ¬ simpleHopf (gg.erase (intermediate 3, cA)) := by
  have he : gg.erase (intermediate 3, cA) =
      [(cA, intermediate 3), (intermediate 3, cB), (cA, cO),
       (cO, intermediate 3), (cB, ![0, 1, 0, 0]), (![2, 1, 0, 0], ![3, 0, 0, 0]), (cB, cO)] := by
    decide
  rw [he]
  rintro ⟨v, dv, h, dh, ω, vel, q, hv, -, hb, -⟩
  have h2 := hb 2
  have p1 := hv (cA, intermediate 3) (by simp)
  have p2 := hv (cA, cO) (by simp)
  simp [balance, intermediate, cO, cA, cB] at h2 p1 p2
  linarith

end OMA.W277b

open OMA.S_arxiv_2405_16179 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_16179.main) := by
  intro h
  have := h 4 OMA.W277b.gg 3 OMA.W277b.cA OMA.W277b.cB (by decide) (by decide) rfl rfl
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact OMA.W277b.not_rhs (this.mp OMA.W277b.lhs)
