import Mathlib

/-! # Combinatorial classes where not almost all objects are asymmetric

https://mathoverflow.net/questions/462723

Example: permutations on the label set, viewed as directed cycle covers. A relabeling
is an automorphism exactly when it commutes with the successor permutation.
-/
namespace OMA.S_mo_462723

abbrev P (n : ℕ) := Equiv.Perm (Fin n)

def asymmetric (n : ℕ) (p : P n) : Prop :=
  ∀ s : P n, (∀ i, s (p i) = p (s i)) → s = 1

noncomputable def proportion (n : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (asymmetric n)).card : ℝ) / Fintype.card (P n)

theorem main : ¬ Filter.Tendsto proportion Filter.atTop (nhds 1) := by sorry
end OMA.S_mo_462723
