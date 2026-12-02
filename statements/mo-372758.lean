import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Do ordinary character tables determine Brauer character tables?

Source: https://mathoverflow.net/questions/372758
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We compare the ordinary tables over ℂ and the absolute Brauer tables at a prime p.
Rows are the characters of the irreducible representations. A Brauer character
sums the characteristic-zero lifts of the eigenvalues at a p-regular element.
A common prime-to-p exponent m and a common identification of m-th roots of
unity give the lifts. Equality of tables allows relabeling rows and columns.
-/

namespace OMA.S_mo_372758

abbrev SquareMatrix (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K

/-- An irreducible matrix representation has no proper nonzero invariant subspace. -/
def IsIrreducible {G K : Type} [Group G] [Field K] {n : ℕ}
    (ρ : G →* (SquareMatrix K n)ˣ) : Prop :=
  0 < n ∧
    ∀ W : Submodule K (Fin n → K),
      (∀ g v, v ∈ W → (ρ g).val.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The irreducible ordinary characters as functions on conjugacy classes. -/
def OrdinaryRows (G : Type) [Group G] : Set (ConjClasses G → ℂ) :=
  {χ | ∃ (n : ℕ) (ρ : G →* (SquareMatrix ℂ n)ˣ), IsIrreducible ρ ∧
    ∀ g, χ (ConjClasses.mk g) = (ρ g).val.trace}

abbrev RegularClasses (G : Type) [Group G] (p : ℕ) :=
  {c : ConjClasses G // ∃ g : G, ConjClasses.mk g = c ∧ (orderOf g).Coprime p}

/-- Irreducible Brauer characters computed by diagonalizing the prime-to-p elements. -/
def BrauerRows (G K : Type) [Group G] [Field K] (p m : ℕ)
    (liftRoot : rootsOfUnity m K ≃* rootsOfUnity m ℂ) : Set (RegularClasses G p → ℂ) :=
  {χ | ∃ (n : ℕ) (ρ : G →* (SquareMatrix K n)ˣ), IsIrreducible ρ ∧
      ∀ (c : RegularClasses G p) (g : G), ConjClasses.mk g = c.val →
        ∃ (eigenvalues : Fin n → rootsOfUnity m K) (B : (SquareMatrix K n)ˣ),
          (ρ g).val =
            B.val * Matrix.diagonal (fun i => (eigenvalues i).val.val) * B.inv ∧
          χ c = ∑ i, (liftRoot (eigenvalues i)).val.val}

/-- Two tables agree up to independent bijections of their rows and columns. -/
def SameTable {A B : Type} (rowsA : Set (A → ℂ)) (rowsB : Set (B → ℂ)) : Prop :=
  ∃ (cols : A ≃ B) (rows : ↥rowsA ≃ ↥rowsB),
    ∀ (r : rowsA) (a : A), r.val a = (rows r).val (cols a)

/-- Equal ordinary character tables imply equal Brauer tables at each prime. -/
theorem main : ∀ (G H K : Type) [Group G] [Group H] [Finite G] [Finite H]
    [Field K] [IsAlgClosed K] (p m : ℕ) [CharP K p],
    p.Prime → 0 < m → m.Coprime p →
    (∀ g : G, (orderOf g).Coprime p → orderOf g ∣ m) →
    (∀ h : H, (orderOf h).Coprime p → orderOf h ∣ m) →
    ∀ liftRoot : rootsOfUnity m K ≃* rootsOfUnity m ℂ,
      SameTable (OrdinaryRows G) (OrdinaryRows H) →
      SameTable (BrauerRows G K p m liftRoot) (BrauerRows H K p m liftRoot) := by
  sorry

end OMA.S_mo_372758
