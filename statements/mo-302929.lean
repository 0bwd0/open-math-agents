import Mathlib

/-!
# A largest lattice of a given Vapnik-Chervonekis dimension
[Source](https://mathoverflow.net/questions/302929)
-/

namespace OMA.S_mo_302929

noncomputable section

open Classical in
/-- The family of principal ideals `{y ∈ L | y ≤ x}` of a finite lattice `L`. -/
def principalIdeals (L : Type) [Fintype L] [Lattice L] : Finset (Finset L) :=
  Finset.univ.image (fun x : L => Finset.univ.filter (· ≤ x))

open Classical in
/-- The Vapnik-Chervonenkis dimension of a finite lattice `L`, defined as the VC-dimension
of its family of principal ideals. -/
def latticeVCDim (L : Type) [Fintype L] [Lattice L] : ℕ :=
  (principalIdeals L).vcDim

theorem main :
    ∀ (k n : ℕ), 0 < k → 0 < n →
      ∀ (L : Type) [Fintype L] [Lattice L] [BoundedOrder L],
        latticeVCDim L ≤ k →
        Nat.card {x : L // SupIrred x} ≤ n * k →
        Nat.card {x : L // InfIrred x} ≤ n * k →
        Fintype.card L ≤ Fintype.card (Fin k → Fin (n + 1)) := by
  sorry

end

end OMA.S_mo_302929
