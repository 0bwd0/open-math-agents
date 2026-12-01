import Mathlib

/-! # Clique cover number of a generalized Kneser graph K(n,4,2)
https://mathoverflow.net/questions/363198
-/
namespace OMA.S_mo_363198

abbrev Vertex (n : ℕ) := {s : Finset (Fin n) // s.card = 4}

/-- A label selects a covering clique for each vertex. -/
def CliqueLabeling (n k : ℕ) (f : Vertex n → Fin k) : Prop :=
  ∀ a b, a ≠ b → f a = f b → (a.val ∩ b.val).card ≤ 1

/-- A rounded lower bound obtained from the cliques through a fixed point. -/
theorem main : ∀ n k : ℕ, 4 ≤ n → ∀ f : Vertex n → Fin k, CliqueLabeling n k f →
    (n - 1).choose 3 ≤ k * ((n - 1) / 3) := by sorry

end OMA.S_mo_363198
