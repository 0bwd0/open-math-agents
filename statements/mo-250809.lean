import Mathlib

/-! # When does a characteristic subgroup remain characteristic in the profinite completion?
https://mathoverflow.net/questions/250809

Sufficient condition: the subgroup is verbal. The result only needs the dense
canonical homomorphism, so is stated for any dense homomorphism to a topological group.
-/
namespace OMA.S_mo_250809

inductive Word where
  | var (i : ℕ)
  | mul (u v : Word)
  | inv (u : Word)
  | one

def Word.eval {G : Type*} [Group G] (x : ℕ → G) : Word → G
  | .var i => x i
  | .mul u v => u.eval x * v.eval x
  | .inv u => (u.eval x)⁻¹
  | .one => 1

def verbal (W : Set Word) (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure {g | ∃ w ∈ W, ∃ x : ℕ → G, w.eval x = g}

theorem main : ∀ (F P : Type*) [Group F] [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] (j : F →* P), DenseRange j → ∀ (W : Set Word)
    (e : P ≃* P), Continuous e → Continuous e.symm →
    e '' closure (j '' (verbal W F : Set F)) = closure (j '' (verbal W F : Set F)) := by sorry

end OMA.S_mo_250809
