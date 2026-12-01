import OMAStatements.S_mo_334247
import Mathlib
open OMA.S_mo_334247 MvPolynomial

private theorem counterexample (k : Type) [Field k] [CharZero k] : ∃ p q : P k, (p ≠ X 0 ∨ q ≠ X 1) ∧ (∃ u : k, u ≠ 0 ∧ pderiv 0 p * pderiv 1 q - pderiv 1 p * pderiv 0 q = C u) ∧ ∃ n : D, ∃ c : k, HasLead p n c ∧ HasLead q n (-c) := by
  let a : D := Finsupp.single 0 1
  let b : D := Finsupp.single 1 1
  have hw : weight b < weight a := by norm_num [weight, a, b, Finsupp.single_apply]
  have hba : b ≠ a := fun e => (ne_of_lt hw) (congrArg weight e)
  refine ⟨X 0, X 1 - X 0, Or.inr ?_, ⟨1, one_ne_zero, ?_⟩, a, 1, ?_, ?_⟩
  · intro h
    have hz : (X 0 : P k) = 0 := by linear_combination -h
    exact X_ne_zero _ hz
  · simp [pderiv_X_self, pderiv_X_of_ne]
  · refine ⟨?_, one_ne_zero, ?_⟩
    · simp [a, coeff_X]
    · intro m hm hn
      rw [support_X, Finset.mem_singleton] at hm
      exact (hn hm).elim
  · refine ⟨?_, neg_ne_zero.mpr one_ne_zero, ?_⟩
    · rw [coeff_sub, coeff_X, coeff_X, if_neg hba, if_pos rfl, zero_sub]
    · intro m hm hn
      have hm' := support_sub (Fin 2) (X 1 : P k) (X 0) hm
      rw [support_X, support_X, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hm'
      rcases hm' with he | he
      · exact he ▸ hw
      · exact (hn he).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334247.main) := by
  intro h
  obtain ⟨p, q, hn, hj, hl⟩ := counterexample ℚ
  have hid := h ℚ p q hj hl
  exact hn.elim (fun hp => hp hid.1) (fun hq => hq hid.2)
