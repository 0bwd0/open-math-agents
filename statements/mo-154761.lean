import Mathlib

/-! # Finding a basis for the span of a matrix group, efficiently?
https://mathoverflow.net/questions/154761

The absolute irreducibility question in part (2). Invariance is tested on the given generators.
-/
namespace OMA.S_mo_154761

abbrev Mat (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F

def Irr {F : Type*} [Field F] {n k : ℕ} (g : Fin k → Mat F n) : Prop :=
  ∀ W : Submodule F (Fin n → F), (∀ i v, v ∈ W → (g i).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main : ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ), 0 < n → 0 < k →
    ∀ g : Fin k → (Mat F n)ˣ,
    ¬ ringChar F ∣ Nat.card (Subgroup.closure (Set.range g)) →
    Irr (fun i => (g i : Mat F n)) →
    Irr (fun i => (g i : Mat F n).map (algebraMap F (AlgebraicClosure F))) := by sorry

end OMA.S_mo_154761
