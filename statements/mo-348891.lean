import Mathlib
/-! # Distance queries to reconstruct an unknown graph
https://mathoverflow.net/questions/348891 -/
namespace OMA.S_mo_348891

def pins {n : ℕ} (G : SimpleGraph (Fin n)) (Q : Finset (Fin n)) : Prop :=
  ∀ H : SimpleGraph (Fin n), H.Connected → (∀ q ∈ Q, ∀ v, H.dist q v = G.dist q v) → H = G

/-- Labeled paths: their graph metric is a segment of the integer line. -/
def isPathMetric {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ f : Fin n ≃ Fin n, ∀ x y, G.dist x y = Nat.dist (f x).val (f y).val

theorem main : (∀ (n : ℕ) (s : Fin n) (G : SimpleGraph (Fin n)), G.Connected →
    pins G (Finset.univ.erase s)) ∧
    (∀ (n : ℕ) (s : Fin n) (G : SimpleGraph (Fin n)), G.Connected → isPathMetric G →
      ∀ t : Fin n, (∀ v, G.dist s v ≤ G.dist s t) → pins G {s, t}) := by sorry
end OMA.S_mo_348891
