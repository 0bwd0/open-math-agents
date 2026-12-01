import Mathlib

/-!
# Regular graphs with unimodal subdegrees that are not distance-regular
[Source](https://mathoverflow.net/questions/167669)
-/

namespace OMA.S_mo_167669

noncomputable def subdegree {V : Type*} (G : SimpleGraph V) (α : V) (i : ℕ) : ℕ :=
  Nat.card {v : V // G.dist α v = i}

def IsUnimodal (f : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ m ≤ d,
    (∀ i j, i ≤ j → j ≤ m → f i ≤ f j) ∧
    (∀ i j, m ≤ i → i ≤ j → j ≤ d → f j ≤ f i)

noncomputable def HasUnimodalSubdegrees {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ α : V, IsUnimodal (subdegree G α) G.diam

noncomputable def IsDistanceRegular {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  ∀ (i j k : ℕ) (u₁ v₁ u₂ v₂ : V),
    G.dist u₁ v₁ = k → G.dist u₂ v₂ = k →
    Nat.card {w : V // G.dist u₁ w = i ∧ G.dist v₁ w = j} =
    Nat.card {w : V // G.dist u₂ w = i ∧ G.dist v₂ w = j}

theorem main :
    ∀ n : ℕ, 3 ≤ n →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.Connected ∧
        G.IsRegularOfDegree (n + 1) ∧
        G.diam = 3 ∧
        HasUnimodalSubdegrees G ∧
        ¬ IsDistanceRegular G := by
  sorry

end OMA.S_mo_167669
