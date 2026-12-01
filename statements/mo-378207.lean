import Mathlib

/-! # Clustering of vertices in an n-dimensional cube
Source: https://mathoverflow.net/questions/378207
-/
namespace OMA.S_mo_378207
abbrev Vertex (n : ℕ) := Fin n → Bool
/-- Edge distance: one bit flip for each differing coordinate. -/
def dist {n : ℕ} (x y : Vertex n) : ℕ := ∑ i, if x i = y i then 0 else 1

def cost {n : ℕ} (A : Finset (Vertex n)) (x : Vertex n) := ∑ v ∈ A, dist x v

def flips {n : ℕ} (A : Finset (Vertex n)) (i : Fin n) (b : Bool) : ℕ :=
  ∑ v ∈ A, if b = v i then 0 else 1

def median {n : ℕ} (A : Finset (Vertex n)) : Vertex n := fun i =>
  if flips A i false ≤ flips A i true then false else true

def score {n : ℕ} (A : Finset (Vertex n)) : ℕ := ∑ i, min (flips A i false) (flips A i true)

def cuts {n : ℕ} (S : Finset (Vertex n)) := S.powerset

theorem main : ∀ (n : ℕ) (S : Finset (Vertex n)), ∃ A ∈ cuts S,
    cost A (median A) + cost (S \ A) (median (S \ A)) = score A + score (S \ A) ∧
    (∀ B ∈ cuts S, score A + score (S \ A) ≤ score B + score (S \ B)) ∧
    ∀ B ∈ cuts S, ∀ x y : Vertex n, score A + score (S \ A) ≤ cost B x + cost (S \ B) y := by sorry
end OMA.S_mo_378207
