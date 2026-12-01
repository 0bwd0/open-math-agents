import Mathlib

/-!
# The two-variable case of the minimal-DNF count

For two Boolean variables, exactly four Boolean functions have shortest DNF
length two and a shortest DNF with two variable entries. A term chooses, for
each variable, either no literal or a positive/negative literal. We check
all Boolean functions and all such terms, including the empty DNF and
single-term alternatives, so that the minimality condition is explicit.

Source: https://mathoverflow.net/questions/232311
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_232311

abbrev Input := Fin 2 → Bool
abbrev Term := Fin 2 → Option Bool

def evalTerm (p : Term) (x : Input) : Bool :=
  decide (∀ i, p i = none ∨ p i = some (x i))

def weight (p : Term) : ℕ := ((Finset.univ : Finset (Fin 2)).filter (fun i => p i ≠ none)).card

def Good (f : Input → Bool) : Prop :=
  f ≠ (fun _ => false) ∧ (¬ ∃ p : Term, ∀ x, f x = evalTerm p x) ∧
  ∃ p q : Term, weight p + weight q = 2 ∧ ∀ x, f x = (evalTerm p x || evalTerm q x)

instance (f : Input → Bool) : Decidable (Good f) := by
  unfold Good
  infer_instance

theorem main : (Finset.univ.filter Good).card = 4 := by sorry

end OMA.S_mo_232311