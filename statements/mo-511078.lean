import Mathlib

/-!
# MathOverflow 511078, removing the subsequence in automatic uniformity

Source: https://mathoverflow.net/questions/511078

The second question asks what can be proved in Proposition 2.1(i) of the
Analytic Number Theory Exponents Database blueprint without passing to an
arbitrary subsequence. A nonempty variable set is a sequence of nonempty
types, and a variable element is a choice from every type. Boundedness
means boundedness by one real constant over the current index sequence.

The full sequence has a uniform bound on a tail if and only if each
variable element gives a bounded sequence of values. The tail is necessary
in general, since a single exceptional index can have unbounded range.

MathOverflow status: Willie Wong explained the role of the ambient sequence and that a subsequence is unnecessary. Remark 2.2 of the blueprint gives the tail formulation.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_511078

/-- Every choice sequence has bounded values, with bound depending on the choice. -/
def individuallyBounded {E : ℕ → Type} (f : (i : ℕ) → E i → ℂ) : Prop :=
  ∀ x : (i : ℕ) → E i, ∃ C : ℝ, ∀ i, ‖f i (x i)‖ ≤ C

/-- One bound works simultaneously over the domains at all indices in a tail. -/
def boundedOnTail {E : ℕ → Type} (f : (i : ℕ) → E i → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ i, N ≤ i → ∀ x : E i, ‖f i x‖ ≤ C

/-- One bound works simultaneously at every index, including the initial ones. -/
def boundedEverywhere {E : ℕ → Type} (f : (i : ℕ) → E i → ℂ) : Prop :=
  ∃ C : ℝ, ∀ i, ∀ x : E i, ‖f i x‖ ≤ C

theorem main :
    (∀ (E : ℕ → Type) (f : (i : ℕ) → E i → ℂ), (∀ i, Nonempty (E i)) →
      (individuallyBounded f ↔ boundedOnTail f)) ∧
    (∃ f : ℕ → ℂ → ℂ, individuallyBounded f ∧ ¬ boundedEverywhere f) := by
  sorry

end OMA.S_mo_511078
