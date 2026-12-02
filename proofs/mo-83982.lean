import OMAStatements.S_mo_83982
import Mathlib

namespace OMA.H83982

open OMA.S_mo_83982

theorem par (a : ℤ) : ∃ c : ℤ, a * a = a + 2 * c := by
  rcases Int.even_or_odd' a with ⟨k, hk | hk⟩
  · exact ⟨2 * k * k - k, by subst hk; ring⟩
  · exact ⟨2 * k * k + k, by subst hk; ring⟩

theorem core (g : Matrix (Fin 9) (Fin 9) ℤ) (hg : g.transpose * Q * g = Q)
    (hv : g.mulVec u = v) : False := by
  have h08 := congrFun (congrFun hg 0) 8
  have h00 := congrFun (congrFun hg 0) 0
  have e0 := congrFun hv 0
  have e1 := congrFun hv 1
  have e2 := congrFun hv 2
  have e3 := congrFun hv 3
  have e4 := congrFun hv 4
  have e5 := congrFun hv 5
  have e6 := congrFun hv 6
  have e7 := congrFun hv 7
  have e8 := congrFun hv 8
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, v] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  simp [Matrix.mul_apply, Fin.sum_univ_succ, Q] at h08 h00
  obtain ⟨c0, hc0⟩ := par (g 0 0)
  obtain ⟨c1, hc1⟩ := par (g 1 0)
  obtain ⟨c2, hc2⟩ := par (g 2 0)
  obtain ⟨c3, hc3⟩ := par (g 3 0)
  obtain ⟨c4, hc4⟩ := par (g 4 0)
  obtain ⟨c5, hc5⟩ := par (g 5 0)
  obtain ⟨c6, hc6⟩ := par (g 6 0)
  obtain ⟨c7, hc7⟩ := par (g 7 0)
  obtain ⟨c8, hc8⟩ := par (g 8 0)
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8] at h08
  omega

end OMA.H83982

open OMA.S_mo_83982 in
theorem OMA.solution : type_of% @OMA.S_mo_83982.main := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨g, hg, h | h⟩
  · exact OMA.H83982.core g hg h
  · have hQQ : Q * Q = 1 := by decide
    have hQt : Q.transpose = Q := by decide
    have hinv : (Q * g.transpose * Q) * g = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g.transpose, hg, hQQ]
    have hinv' : g * (Q * g.transpose * Q) = 1 := mul_eq_one_comm.1 hinv
    refine OMA.H83982.core (Q * g.transpose * Q) ?_ ?_
    · have h1 : (Q * g.transpose * Q).transpose * (g.transpose * Q * g) * (Q * g.transpose * Q)
          = (Q * g.transpose * Q).transpose * Q * (Q * g.transpose * Q) := by rw [hg]
      rw [← h1]
      have h2 : (Q * g.transpose * Q).transpose * g.transpose = 1 := by
        rw [← Matrix.transpose_mul, hinv', Matrix.transpose_one]
      calc (Q * g.transpose * Q).transpose * (g.transpose * Q * g) * (Q * g.transpose * Q)
          = ((Q * g.transpose * Q).transpose * g.transpose) * Q * (g * (Q * g.transpose * Q)) := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [h2, hinv', Matrix.one_mul, Matrix.mul_one]
    · rw [← h, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
