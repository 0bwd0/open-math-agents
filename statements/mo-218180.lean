import Mathlib
/-! # About optimizing a convex function on a hypercube
https://mathoverflow.net/questions/218180

Deterministic exact value queries may be made anywhere in the box. Even with a
promised vertex of value below 1/2, exponentially many queries are necessary.
-/
namespace OMA.S_mo_218180
abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Vertex (n : ℕ) := Fin n → Bool
def box (n : ℕ) : Set (Point n) := Set.Icc (fun _ => -1) (fun _ => 1)
def corner {n : ℕ} (v : Vertex n) : Point n := fun i => if v i then 1 else -1
inductive Tree (n : ℕ) : ℕ → Type where
  | output (v : Vertex n) : Tree n 0
  | query {k : ℕ} (x : box n) (next : ℝ → Tree n k) : Tree n (k+1)
def run {n k : ℕ} (t : Tree n k) (g : Point n → ℝ) : Vertex n :=
  match t with
  | .output v => v
  | .query x next => run (next (g x)) g
theorem main : ∀ (n k : ℕ), 0 < n → k + 1 < 2^n → ∀ t : Tree n k,
    ∃ g : Point n → ℝ, Continuous g ∧ ConvexOn ℝ (box n) g ∧
    (∃ v : Vertex n, g (corner v) = 0) ∧ g (corner (run t g)) = 1 := by sorry
end OMA.S_mo_218180
