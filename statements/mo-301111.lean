import Mathlib

/-! # Natural permutation representations of the orthogonal group of a lattice
https://mathoverflow.net/questions/301111

Question 1: every irreducible occurs on shells of arbitrarily large norm.
Occurrence is expressed by an equivariant linear embedding in the shell functions.
-/
namespace OMA.S_mo_301111
abbrev L (n : ℕ) := Fin n → ℤ

def q {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : L n) : ℤ :=
  x ⬝ᵥ A.mulVec x

def orth {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Subgroup (L n ≃ₗ[ℤ] L n) where
  carrier := {g | ∀ x, q A (g x) = q A x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {g h} hg hh x => (hg (h x)).trans (hh x)
  inv_mem' := fun {g} hg x => by simpa using (hg (g.symm x)).symm

abbrev Shell {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (d : ℤ) := {x : L n // q A x = d}

def move {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {d : ℤ} (g : orth A) (x : Shell A d) : Shell A d :=
  ⟨g.val x.val, (g.property x.val).trans x.property⟩

theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : Matrix (Fin n) (Fin n) ℤ), A.PosDef →
    ∀ [Finite (orth A)] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V] (ρ : Representation ℂ (orth A) V),
    (∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) →
    ∀ B : ℕ, ∃ d : ℤ, (B : ℤ) < d ∧ ∃ T : V →ₗ[ℂ] (Shell A d → ℂ),
      Function.Injective T ∧ ∀ g v x, T (ρ g v) (move g x) = T v x := by sorry
end OMA.S_mo_301111
