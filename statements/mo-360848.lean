import Mathlib
/-! # Probability that a random multigraph is simple
https://mathoverflow.net/questions/360848

Shuffle the stubs into ordered, oriented edge slots.  For the bipartite model
use the left stubs as slots and shuffle the right stubs.  The formula counts
vertex words of specified content instead of permutations of individual stubs.
-/
namespace OMA.S_mo_360848
abbrev Stub {n : ℕ} (d : Fin n → ℕ) := (v : Fin n) × Fin (d v)
def SimpleWord {m n : ℕ} (f : Fin m × Bool → Fin n) : Prop :=
  (∀ i, f (i,false) ≠ f (i,true)) ∧ Function.Injective (fun i => s(f (i,false), f (i,true)))
def BipWord {a b : ℕ} {l : Fin a → ℕ} (f : Stub l → Fin b) : Prop :=
  ∀ i, Function.Injective (fun j : Fin (l i) => f ⟨i,j⟩)
noncomputable def words {P : Type} [Fintype P] {n : ℕ} (d : Fin n → ℕ) (ok : (P → Fin n) → Prop) : ℕ :=
  Nat.card {f : P → Fin n // ok f ∧ ∀ v, Nat.card {x // f x = v} = d v}
noncomputable def probability {P : Type} [Fintype P] {n : ℕ} (d : Fin n → ℕ) (ok : (P → Fin n) → Prop) : ℚ :=
  (Nat.card {e : P ≃ Stub d // ok (fun x => (e x).1)} : ℚ) / Nat.card (P ≃ Stub d)
theorem main :
    (∀ (n m : ℕ) (d : Fin n → ℕ), (∀ v, d v ≤ n) → ∑ v, d v = 2*m →
      probability d (@SimpleWord m n) = (words d (@SimpleWord m n) * ∏ v, (d v).factorial : ℕ) / ((2*m).factorial : ℚ)) ∧
    (∀ (a b : ℕ) (l : Fin a → ℕ) (r : Fin b → ℕ), ∑ i, l i = ∑ j, r j →
      probability r (@BipWord a b l) = (words r (@BipWord a b l) * ∏ j, (r j).factorial : ℕ) / ((∑ i, l i).factorial : ℚ)) := by sorry
end OMA.S_mo_360848
