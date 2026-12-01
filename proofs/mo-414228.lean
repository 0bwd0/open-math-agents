import OMAStatements.S_mo_414228

open OMA.S_mo_414228
open scoped BigOperators

namespace OMA.P_mo_414228

private lemma edge_monomial {n : ℕ} (e : PairIndex n) (m : ℕ) :
    ((MvPolynomial.X e.1.1 * MvPolynomial.X e.1.2 : MvPolynomial (Fin n) ℕ) ^ m) =
      MvPolynomial.monomial (edgeDegrees e m) 1 := by
  have h1 : (MvPolynomial.X e.1.1 * MvPolynomial.X e.1.2 : MvPolynomial (Fin n) ℕ) =
      MvPolynomial.monomial (Finsupp.single e.1.1 1 + Finsupp.single e.1.2 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
  rw [h1, MvPolynomial.monomial_pow, one_pow]
  congr 1
  simp [edgeDegrees, smul_add, Finsupp.smul_single]

private lemma prod_monomial_one {α ι : Type*} (s : Finset α) (f : α → (ι →₀ ℕ)) :
    (∏ a ∈ s, (MvPolynomial.monomial (f a) (1 : ℕ))) =
      MvPolynomial.monomial (∑ a ∈ s, f a) (1 : ℕ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [MvPolynomial.monomial_zero']
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul, mul_one]

private lemma regularDegree_apply {n d : ℕ} (v : Fin n) :
    regularDegree n d v = d := by
  simp [regularDegree, Finsupp.finsetSum_apply, Finsupp.single_apply]

end OMA.P_mo_414228

theorem OMA.solution : type_of% @OMA.S_mo_414228.main := by
  classical
  intro n d c
  have hcard : Nat.card (RegPseudograph n d × (Fin n → Fin c)) =
      c ^ n * Fintype.card (RegPseudograph n d) := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_eq_fintype_card, mul_comm]
  rw [hcard]
  congr 1
  have hslots : slots n d =
      ∑ a : PairIndex n → Fin (d + 1),
        MvPolynomial.monomial (∑ e : PairIndex n, edgeDegrees e (a e).val) 1 := by
    unfold slots
    have hstep : (∏ e : PairIndex n, ∑ m : Fin (d + 1),
        (MvPolynomial.X e.1.1 * MvPolynomial.X e.1.2 : MvPolynomial (Fin n) ℕ) ^ m.val) =
        ∏ e : PairIndex n, ∑ m : Fin (d + 1), MvPolynomial.monomial (edgeDegrees e m.val) 1 := by
      refine Finset.prod_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => ?_
      exact OMA.P_mo_414228.edge_monomial e m.val
    rw [hstep, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact OMA.P_mo_414228.prod_monomial_one Finset.univ (fun e => edgeDegrees e (a e).val)
  rw [hslots, MvPolynomial.coeff_sum]
  have hcond : ∀ a : PairIndex n → Fin (d + 1),
      (∑ e : PairIndex n, edgeDegrees e (a e).val) = regularDegree n d ↔
        ∀ v : Fin n, (∑ e : PairIndex n, edgeDegrees e (a e).val) v = d := by
    intro a
    constructor
    · intro h v
      rw [h, OMA.P_mo_414228.regularDegree_apply]
    · intro h
      ext v
      rw [h v, OMA.P_mo_414228.regularDegree_apply]
  trans ∑ a : PairIndex n → Fin (d + 1),
      if (∀ v : Fin n, (∑ e : PairIndex n, edgeDegrees e (a e).val) v = d) then 1 else 0
  · rw [Fintype.card_subtype, Finset.card_filter]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [MvPolynomial.coeff_monomial]
    simp only [hcond a]
