import Mathlib

/-! # Saturation with respect to f of an ideal I
https://mathoverflow.net/questions/346180
-/
namespace OMA.S_mo_346180
open MvPolynomial

def sat {R : Type*} [CommRing R] (I : Ideal R) (f : R) : Set R :=
  {g | ∃ n : ℕ, f ^ n * g ∈ I}

/-- Zariski closure: the common zeros of all polynomials vanishing on S. -/
noncomputable def zClosure {k : Type*} [Field k] {d : ℕ} (S : Set (Fin d → k)) :=
  zeroLocus k (vanishingIdeal k S)

theorem main :
    (∀ {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
      (Q : ι → Ideal R), (∀ i, (Q i).IsPrimary) → ∀ f g : R,
      g ∈ sat (⨅ i, Q i) f ↔ ∀ i, f ∉ (Q i).radical → g ∈ Q i) ∧
    (∀ {k : Type*} [Field k] [IsAlgClosed k] (d : ℕ)
      (I : Ideal (MvPolynomial (Fin d) k)) (f : MvPolynomial (Fin d) k),
      zeroLocus k (Ideal.span (sat I f)) =
        zClosure (zeroLocus k I \ zeroLocus k (Ideal.span {f}))) := by sorry
end OMA.S_mo_346180
