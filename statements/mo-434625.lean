import Mathlib
/-! # "Enriched" permutation graph: pseudo-unique map?
Source: https://mathoverflow.net/questions/434625
-/
namespace OMA.S_mo_434625

inductive Color where
  | blue | red | yellow
  deriving DecidableEq

/-- Colors for the pair of positions `a < b` in the one-line permutation. -/
def forward {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) : Color :=
  if p a < p b then
    if ∃ k, a < k ∧ k < b ∧ p a < p k ∧ p k < p b then .yellow else .red
  else
    if ∃ k, a < k ∧ k < b ∧ p b < p k ∧ p k < p a then .yellow else .blue

/-- Undirected enriched color (diagonal unused). -/
def color {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) : Color :=
  forward p (min i j) (max i j)

/-- Any two realizations of the unlabeled input must yield the same word and
assign the same numbers to corresponding vertices. -/
theorem main : ∀ (n : ℕ) (p q : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin n)),
  (∀ i j, i ≠ j → color p i j = color q (f i) (f j)) →
  p = q ∧ ∀ i, p i = q (f i) := by sorry

end OMA.S_mo_434625
