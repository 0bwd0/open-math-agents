import OMAStatements.S_arxiv_2212_12451

namespace OMA.X_arxiv_2212_12451

theorem anti {R : Type} [Ring R] (a b : R) (h : a * b = -(b * a)) (k : ℕ) (hk : Odd k) :
    a ^ k * b ^ k + b ^ k * a ^ k = 0 := by
  have h1 : SemiconjBy a b (-b) := by
    unfold SemiconjBy; rw [h, neg_mul]
  have h2 : SemiconjBy a (b ^ k) (-(b ^ k)) := by
    have := h1.pow_right k; rwa [hk.neg_pow] at this
  have h3 : SemiconjBy (b ^ k) a (-a) := by
    unfold SemiconjBy at h2 ⊢
    rw [neg_mul] at h2 ⊢; rw [h2, neg_neg]
  have h4 : SemiconjBy (b ^ k) (a ^ k) (-(a ^ k)) := by
    have := h3.pow_right k; rwa [hk.neg_pow] at this
  unfold SemiconjBy at h4
  rw [h4, neg_mul, add_neg_cancel]

theorem main_aux {R : Type} [Ring R] (k : ℕ) (hk : Odd k) : ∀ (n : ℕ) (M : Fin n → R),
    (∀ i j, i ≠ j → M i * M j = -(M j * M i)) →
      ∑ i, (M i ^ 2) ^ k = (∑ i, M i ^ k) ^ 2 := by
  intro n
  induction n with
  | zero => intro M _; simp
  | succ n ih =>
    intro M hM
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ih (fun i => M i.succ)
      (fun i j hij => hM _ _ (fun h => hij (Fin.succ_injective _ h)))]
    have hc : M 0 ^ k * (∑ i : Fin n, M i.succ ^ k) + (∑ i : Fin n, M i.succ ^ k) * M 0 ^ k = 0 := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i _
      exact anti _ _ (hM _ _ (Fin.succ_ne_zero i).symm) k hk
    have hsq : (M 0 ^ 2) ^ k = M 0 ^ k * M 0 ^ k := by rw [← pow_mul, mul_comm, pow_mul, sq]
    rw [hsq, sq, sq, add_mul, mul_add, mul_add]
    rw [← sub_eq_zero]
    have : M 0 ^ k * M 0 ^ k + (∑ i : Fin n, M i.succ ^ k) * (∑ i : Fin n, M i.succ ^ k) -
      (M 0 ^ k * M 0 ^ k + M 0 ^ k * ∑ i : Fin n, M i.succ ^ k +
        ((∑ i : Fin n, M i.succ ^ k) * M 0 ^ k +
          (∑ i : Fin n, M i.succ ^ k) * ∑ i : Fin n, M i.succ ^ k)) =
      -(M 0 ^ k * (∑ i : Fin n, M i.succ ^ k) + (∑ i : Fin n, M i.succ ^ k) * M 0 ^ k) := by
      abel
    rw [this, hc, neg_zero]

end OMA.X_arxiv_2212_12451

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_12451.main := by
  intro R _ n M hM k hk
  exact OMA.X_arxiv_2212_12451.main_aux k hk n M hM
