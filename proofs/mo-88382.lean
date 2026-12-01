import OMAStatements.S_mo_88382
import Mathlib
open OMA.S_mo_88382
open scoped ENNReal BigOperators
private lemma action {L : ℕ} {d : Fin L → ℕ} (a : Fin L → ℝ≥0∞) (s : State d) (G : State d → ℝ≥0∞) : (∑ t, kernel a s t * G t) = ∑ j, a j * G (step s j) := by
  classical
  simp only [kernel, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp
private lemma calcWords {L : ℕ} {d : Fin L → ℕ} (a : Fin L → ℝ≥0∞) (F : State d → ℝ≥0∞) (k : ℕ) (s : State d) :
    (∑ w : Fin k → Fin L, (∏ r, a (w r)) * F (collect s k w)) = ∑ t, (kernel a ^ k) s t * F t := by
  classical
  induction k generalizing s with
  | zero => simp [collect, Matrix.one_apply, ite_mul]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => Fin L)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have ht (j : Fin L) (w : Fin k → Fin L) : Fin.tail (e (j,w)) = w := by funext i; simp [e, Fin.tail, Fin.consEquiv_apply]
    simp only [Fin.prod_univ_succ, collect, ht, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, ih]
    rw [pow_succ']
    symm
    simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact action a s (fun u => ∑ t, (kernel a ^ k) u t * F t)

theorem OMA.solution : type_of% @OMA.S_mo_88382.main := by
  intro L hL a ha d hd N hN hcap
  unfold meanDraws
  apply tsum_congr
  intro k
  simpa only [mul_ite, mul_one, mul_zero] using calcWords a (fun t : State d => if (∑ i, (t i : ℕ)) < N then 1 else 0) k (fun _ => 0)
