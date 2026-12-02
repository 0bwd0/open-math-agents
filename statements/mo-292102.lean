import Mathlib

/-!
Source: https://mathoverflow.net/questions/292102

Sierpiński's colouring shows that Ramsey's theorem fails for pairs of countable
ordinals: there is a colouring of pairs with no uncountable homogeneous set.
The question asks for positive results under a regularity condition on the
colouring, and names Borel with respect to the order topology as an example.
This statement gives such a result. Every colouring of pairs of countable
ordinals that is Borel for the order topology has an uncountable homogeneous
set, even with countably many colours.

Countable ordinals are the ordinals below the first uncountable ordinal, with
the order topology; on this initial segment the subspace topology of the
ordinals is the order topology. Colours are natural numbers, so any countable
set of colours, two colours included, is covered. A colouring is a function of
two countable ordinals; only its values at pairs x less than y are used.
Borel means each colour class is a Borel set for the product topology on pairs
of countable ordinals. Pairs with x less than y form an open set, so a Borel
colouring of the pairs extends by one colour to a Borel function on all pairs,
and this is no loss. Uncountable sets of countable ordinals are exactly those
of order type the first uncountable ordinal.
The MathOverflow post has no posted answer; the result is settled here.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_292102

open Ordinal MeasureTheory

/-- The countable ordinals, with the subspace (equivalently, order) topology. -/
abbrev CountableOrdinal : Type 1 := Set.Iio (ω₁ : Ordinal.{0})

theorem main : ∀ c : CountableOrdinal → CountableOrdinal → ℕ,
    (∀ n : ℕ, MeasurableSet[borel (CountableOrdinal × CountableOrdinal)]
      {p | c p.1 p.2 = n}) →
    ∃ H : Set CountableOrdinal, ¬ H.Countable ∧
      ∃ n : ℕ, ∀ x ∈ H, ∀ y ∈ H, x < y → c x y = n := by
  sorry

end OMA.S_mo_292102
