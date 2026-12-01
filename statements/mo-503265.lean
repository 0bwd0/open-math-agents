import Mathlib

/-!
# Traces mixing tensor products of Fourier coefficients on finite symmetric groups

Source: https://mathoverflow.net/questions/503265

The question: let `G` be a finite (symmetric) group, `f : G → {0,1}` a Boolean function with
`f x = f x⁻¹`, and for a unitary representation `σ : G → U(d_σ)` let
`f^(σ) = E_{x ∈ G} [f x • (σ x)^*]` be the normalized Fourier coefficient.  For irreducible
unitary representations `ρ_1, ..., ρ_k` of `G`, does

  `Tr ( ( (⊗_i f^(ρ_i)) * f^(⊗_i ρ_i) )^2 ) ≥ 0`

always hold?  `main` is this claim (the affirmative answer), for all symmetric groups.

Conventions and reading choices.
* The group is `Equiv.Perm (Fin n)` for an arbitrary `n` (the title and the last paragraph of
  the question restrict to symmetric groups `S_n`; this is the narrowest reading of
  `finite (symmetric) group`, so a counterexample to `main` also refutes the claim for
  arbitrary finite groups).
* `k` is an arbitrary natural number and the `ρ i` need not be distinct or inequivalent.
* A unitary representation of dimension `d` is a monoid homomorphism
  `G →* Matrix.unitaryGroup (Fin d) ℂ`; it is irreducible (`IsIrreducible`) when `0 < d` and the
  only subspaces of `Fin d → ℂ` invariant under all `ρ g` are `⊥` and `⊤`.
* `f` is complex valued with values in `{0, 1}`; evenness is `f x⁻¹ = f x`.
* `fourier f σ = |G|⁻¹ • ∑ x, f x • (σ x)ᴴ` (expectation = normalized sum over the group).
* The tensor product of matrices is the `k`-fold Kronecker product `kron`, indexed by the
  tuples `∀ i, Fin (d i)`: `kron M a b = ∏ i, M i (a i) (b i)`; the tensor product
  representation is `x ↦ kron (fun i => ρ i x)`.
* The square is the square of the matrix inside the trace, `Tr (M ^ 2)` with
  `M = (⊗ f^(ρ_i)) * f^(⊗ ρ_i)` (for `k = 1` this is `Tr (f^(ρ) ^ 4)`, the 4-norm mentioned in
  the question; the other reading `(Tr M) ^ 2` is trivial since `Tr M` is real).
* `Tr (M ^ 2)` is a complex number (it is in fact real); `≥ 0` is stated for its real part.
-/

namespace OMA.S_mo_503265

open Matrix

/-- The `k`-fold Kronecker (tensor) product of square complex matrices, indexed by tuples. -/
def kron {k : ℕ} {d : Fin k → ℕ} (M : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    Matrix (∀ i, Fin (d i)) (∀ i, Fin (d i)) ℂ :=
  fun a b => ∏ i, M i (a i) (b i)

/-- The normalized Fourier coefficient `E_x [f x • (σ x)^*]` of `f` at a matrix valued `σ`. -/
noncomputable def fourier {G ι : Type} [Fintype G] (f : G → ℂ) (σ : G → Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (Fintype.card G : ℂ)⁻¹ • ∑ x, f x • (σ x)ᴴ

/-- Irreducibility of a unitary matrix representation: positive dimension and no invariant
subspace other than `⊥` and `⊤`. -/
def IsIrreducible {G : Type} [Group G] {d : ℕ} (σ : G →* unitaryGroup (Fin d) ℂ) : Prop :=
  0 < d ∧ ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ g, ∀ v ∈ W, (σ g).1.mulVec v ∈ W) → W = ⊥ ∨ W = ⊤

theorem main : ∀ (n k : ℕ) (d : Fin k → ℕ)
    (ρ : ∀ i, Equiv.Perm (Fin n) →* unitaryGroup (Fin (d i)) ℂ),
    (∀ i, IsIrreducible (ρ i)) →
    ∀ f : Equiv.Perm (Fin n) → ℂ, (∀ x, f x = 0 ∨ f x = 1) → (∀ x, f x⁻¹ = f x) →
    0 ≤ (trace ((kron (fun i => fourier f (fun x => (ρ i x).1)) *
      fourier f (fun x => kron (fun i => (ρ i x).1))) ^ 2)).re := by
  sorry

end OMA.S_mo_503265
