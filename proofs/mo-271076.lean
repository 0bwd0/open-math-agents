import OMAStatements.S_mo_271076
import Mathlib

open OMA.S_mo_271076

private theorem smaller {k : ℕ} (a : Fin k → ℕ) (i : Fin k) (s : Fin (a i)) : (∑ j, rest a i s j) < ∑ j, a j := by
  unfold rest
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have h := Finset.sum_update_of_mem (Finset.mem_univ i) a (a i)
  rw [Function.update_eq_self] at h
  omega

private theorem wordFinite {k : ℕ} (a : Fin k → ℕ) : Finite (Words a) := by
  have ih (i : Fin k) (s : Fin (a i)) : Finite (Words (rest a i s)) := wordFinite (rest a i s)
  rw [Words.eq_def a]
  infer_instance
termination_by ∑ i, a i
decreasing_by apply smaller

private theorem wordEq (k : ℕ) : CatalanEquation (k := k) (fun a => Nat.card (Words a)) := by
  intro a
  have ih (b : Fin k → ℕ) : Finite (Words b) := wordFinite b
  change Nat.card (Words a) = _
  conv_lhs => rw [Words.eq_def a]
  simp only [Nat.card_sum, Nat.card_sigma, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

private theorem uniq {k : ℕ} (c : (Fin k → ℕ) → ℕ) (hc : CatalanEquation c) (a : Fin k → ℕ) : c a = Nat.card (Words a) := by
  have h := wordEq k a
  dsimp only at h
  rw [hc a, h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  rw [uniq c hc (rest a i s)]
termination_by ∑ i, a i
decreasing_by apply smaller

theorem OMA.solution : type_of% @OMA.S_mo_271076.main := by
  intro k
  exact ⟨wordEq k, fun c hc a => uniq c hc a⟩
