import Mathlib
/-! # Captured Killer numbers of a graph
https://mathoverflow.net/questions/499982 -/
namespace OMA.S_mo_499982

noncomputable def suspects {V : Type} (G : SimpleGraph V) (x : V) (W : Finset V) : Set V :=
  {y | ∀ v ∈ W, G.edist y v = G.edist x v}

def guarantees {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (W : Finset V), k ≤ W.card → ∀ x : V, suspects G x W = {x}

/-- Pairwise scan of the distance matrix: compare two rows and count equal entries. -/
def scan {V D : Type} [Fintype V] [DecidableEq V] [DecidableEq D] (d : V → V → D) : ℕ :=
  Finset.univ.sup fun x => Finset.univ.sup fun y =>
    if x = y then 0 else (Finset.univ.filter fun v => d y v = d x v).card + 1

theorem main : ∀ {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    guarantees G k ↔ scan G.edist ≤ k := by sorry
end OMA.S_mo_499982
