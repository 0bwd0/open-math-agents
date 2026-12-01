import Mathlib

/-! # Estimating the largest radius making each ball in a finite metric space into a tree
https://mathoverflow.net/questions/417254

We take the class of complete bipartite graphs with uniform positive integral edge length.
The finite tree-metric criterion used here is the four-point condition together with
existence of all triple branch points in the set itself (no auxiliary Steiner vertices).
-/
namespace OMA.S_mo_417254

def side {m n : ℕ} : Fin m ⊕ Fin n → Bool := Sum.elim (fun _ => false) (fun _ => true)

/-- Weighted shortest-path distance in the complete bipartite graph. -/
def D {m n : ℕ} (L : ℕ) (x y : Fin m ⊕ Fin n) : ℕ :=
  if x = y then 0 else if side x = side y then 2*L else L

def TreeOn {α : Type*} (d : α → α → ℕ) (S : Set α) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c)) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∃ t ∈ S,
    d a b = d a t + d t b ∧ d b c = d b t + d t c ∧ d a c = d a t + d t c)

theorem main : ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∀ L : ℕ, 0 < L →
    IsGreatest {r : ℕ | ∀ x : Fin m ⊕ Fin n, TreeOn (D L) {y | D L x y ≤ r}} (2*L-1) := by sorry
end OMA.S_mo_417254
