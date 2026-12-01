import Mathlib

/-!
# Questions on the proof of Proposition 2.1(i) in the “Cheap Nonstandard Analysis” framework

Source: https://mathoverflow.net/questions/511078

The natural numbers enumerate positions of the original ambient sequence. The type `E i`
represents the elements of its nonempty set at position `i`. A section `∀ i, E i` is a
variable element. On the subsequence selected by a strictly increasing `s`, membership
means that the element at position `n` has type `E (s n)`.

The first clause shows that each such subsequence section extends to the original sequence
with the same values at the selected positions. If its function values exceed every fixed
bound along the subsequence, they exceed every fixed bound along the extension as well.

The second clause uses the blueprint's definition of `O(1)`, with a bound at every original
position for each section. It characterizes this hypothesis by a uniform bound on a tail,
which gives Proposition 2.1(i) by taking `s n = N + n`. Under the same hypothesis, a bound
at every original position exists exactly when each individual fiber has a bound. The
last clause gives a counterexample to the bound at every original position using a fixed
nonempty domain of real numbers.
-/

namespace OMA.S_mo_511078

universe u

/-- Each variable element has its own fixed bound on the original sequence. -/
def BoundedOnSections {E : ℕ → Type u} (f : ∀ i, E i → ℂ) : Prop :=
  ∀ x : (∀ i, E i), ∃ C : ℝ, ∀ i, ‖f i (x i)‖ ≤ C

/-- One fixed bound works for all elements at every position from `N` onward. -/
def UniformBoundFrom {E : ℕ → Type u} (f : ∀ i, E i → ℂ) (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ i, N ≤ i → ∀ x : E i, ‖f i x‖ ≤ C

/-- Subsequence membership, extension, and uniform boundedness in Proposition 2.1(i). -/
theorem main :
    (∀ (E : ℕ → Type u) (f : ∀ i, E i → ℂ), (∀ i, Nonempty (E i)) →
      (∀ (s : ℕ → ℕ), StrictMono s → ∀ y : (∀ n, E (s n)),
        ∃ x : (∀ i, E i), (∀ n, x (s n) = y n) ∧
          ((∀ C : ℝ, ∃ n, C < ‖f (s n) (y n)‖) →
            ∀ C : ℝ, ∃ i, C < ‖f i (x i)‖)) ∧
      (BoundedOnSections f ↔ ∃ N, UniformBoundFrom f N) ∧
      (BoundedOnSections f →
        (UniformBoundFrom f 0 ↔ ∀ i, ∃ C : ℝ, ∀ x : E i, ‖f i x‖ ≤ C))) ∧
    (∃ f : ℕ → ℝ → ℂ, BoundedOnSections (E := fun _ => ℝ) f ∧
      ¬ UniformBoundFrom (E := fun _ => ℝ) f 0) := by
  sorry

end OMA.S_mo_511078
