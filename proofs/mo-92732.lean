import OMAStatements.S_mo_92732
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_92732.main := by
  classical
  intro n A p q hpq hs hp hq hrest r hr hrow hpos
  let v : Fin n → ℝ := fun _ => 1
  have hv : A.mulVec v = r • v := by
    funext i
    simpa [v, Matrix.mulVec, dotProduct] using hrow i
  refine ⟨v, fun _ => zero_lt_one, hv, ?_⟩
  intro μ w hw he
  by_cases hc : ∀ i, w i = w p
  · left
    have hn : w p ≠ 0 := by
      intro hz
      apply hw
      funext i
      exact (hc i).trans hz
    have hh := congrFun he p
    change ∑ j, A p j * w j = μ * w p at hh
    simp_rw [hc, ← Finset.sum_mul, hrow] at hh
    exact ⟨by rcases mul_eq_zero.mp (show (μ-r)*w p = 0 by linarith) with h | h <;> first | linarith | contradiction, w p, funext (fun i => by simpa [v] using hc i)⟩
  · right
    let B := A * A
    have squareEq (x : Fin n → ℝ) (t : ℝ) (ht : A.mulVec x = t • x) (i : Fin n) :
        ∑ j, B i j * x j = t^2 * x i := by
      have hh : B.mulVec x = t • (t • x) := by
        dsimp [B]
        rw [← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul, ht]
      simpa [Matrix.mulVec, dotProduct, pow_two, mul_assoc] using congrFun hh i
    have rows (i : Fin n) : ∑ j, B i j = r^2 := by simpa [v] using squareEq v r hv i
    have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨p, Finset.mem_univ _⟩
    obtain ⟨u, -, hu⟩ := Finset.exists_max_image Finset.univ w hn
    obtain ⟨l, -, hl⟩ := Finset.exists_min_image Finset.univ w hn
    have gap : w l < w u := by
      by_contra! h
      apply hc
      intro i
      have := hl i (Finset.mem_univ _)
      have := hu i (Finset.mem_univ _)
      have := hl p (Finset.mem_univ _)
      have := hu p (Finset.mem_univ _)
      linarith
    have upper : μ^2 * w u < r^2 * w u := by
      rw [← squareEq w μ he u, ← rows u, Finset.sum_mul]
      exact Finset.sum_lt_sum (fun j hj => mul_le_mul_of_nonneg_left (hu j hj) (hpos u j).le) ⟨l, Finset.mem_univ _, mul_lt_mul_of_pos_left gap (hpos u l)⟩
    have lower : r^2 * w l ≤ μ^2 * w l := by
      rw [← squareEq w μ he l, ← rows l, Finset.sum_mul]
      exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hl j hj) (hpos l j).le)
    have prod : 0 < (r^2 - μ^2) * (w u - w l) := by linarith
    have less : μ^2 < r^2 := by
      rcases mul_pos_iff.mp prod with h | h <;> linarith [h.1, h.2]
    simpa [abs_of_pos hr] using sq_lt_sq.mp less
