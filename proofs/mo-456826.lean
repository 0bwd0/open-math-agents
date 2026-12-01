import OMAStatements.S_mo_456826
import Mathlib
open OMA.S_mo_456826
private lemma finishes {n k t : ℕ} (s : Finset (Fin n)) (w : Fin k → Fin n) (h : t+k=2*n) (hlt : t < 2*s.card ∨ (t=0 ∧ s=∅ ∧ 0<n)) : (run s t k w).isSome = true := by
  induction k generalizing t s with
  | zero => have hc := Finset.card_le_univ s; simp at hc; rcases hlt with a|⟨a,b,c⟩ <;> omega
  | succ k ih =>
    simp only [run]; split
    · rfl
    · rename_i hne
      apply ih <;> try omega
      left
      have hc := Finset.card_le_card (Finset.subset_insert (w 0) s)
      rcases hlt with a|⟨rfl,rfl,c⟩
      · omega
      · simp

private lemma mass {n : ℕ} (p : Fin n → ℝ) (hp : ∑ i, p i = 1) (k : ℕ) : (∑ w : Fin k → Fin n, ∏ j, p (w j)) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, ih, mul_one, hp]

private lemma compute {n : ℕ} (p : Fin n → ℝ) (hp : ∑ i, p i = 1) (k : ℕ) (s : Finset (Fin n)) (t : ℕ) : (∑ w : Fin k → Fin n, (∏ j, p (w j)) * ((run s t k w).getD 0 : ℝ)) = value p k s t := by
  induction k generalizing s t with
  | zero => simp [run,value]
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Fin n)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, run, mul_assoc]
    let f := fun (u : Finset (Fin n)) => if 2*u.card=t+1 then (u.card : ℝ) else value p k u (t+1)
    trans ∑ i, p i * f (insert i s)
    · apply Finset.sum_congr rfl; intro i _
      dsimp only [f]; split <;> rename_i h
      · calc
          ∑ x : Fin k → Fin n, p i * ((∏ x_1, p (x x_1)) * (insert i s).card) = p i * (∑ x : Fin k → Fin n, (∏ x_1, p (x x_1))) * (insert i s).card := by
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = p i * (insert i s).card := by rw [mass p hp]; ring
      · calc
          ∑ x : Fin k → Fin n, p i * ((∏ x_1, p (x x_1)) * ((run (insert i s) (t+1) k x).getD 0 : ℝ)) = p i * ∑ x : Fin k → Fin n, (∏ x_1, p (x x_1)) * ((run (insert i s) (t+1) k x).getD 0 : ℝ) := by
            rw [← Finset.mul_sum]
          _ = p i * value p k (insert i s) (t+1) := by rw [ih]
    · change _ = (∑ i ∈ s, p i)*f s + ∑ i ∈ sᶜ, p i*f (insert i s)
      rw [Finset.sum_mul, ← Finset.sum_add_sum_compl s]
      congr 1; apply Finset.sum_congr rfl; intro i hi; rw [Finset.insert_eq_of_mem hi]

theorem OMA.solution : type_of% @OMA.S_mo_456826.main := by
  intro n hn p _ hp
  exact ⟨fun w => finishes ∅ w (by omega) (Or.inr ⟨rfl,rfl,hn⟩), compute p hp _ _ _⟩
