import Mathlib

/-!
# Fourteen sets in a twelve-card deal

Source: https://en.wikipedia.org/wiki/Set_(card_game)
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

This verifies the existence half of the stated twelve-card optimum.
Features are valued in the cyclic group of order three. An unordered
triple is a set precisely when its feature sums are all zero.
-/

namespace OMA.S_wp_set

abbrev Card := Fin 4 → ZMod 3

def setsIn (deal : Finset Card) : ℕ :=
  ((deal.powersetCard 3).filter fun triple => triple.sum id = 0).card

theorem main : ∃ deal : Finset Card, deal.card = 12 ∧ setsIn deal = 14 := by
  sorry

end OMA.S_wp_set