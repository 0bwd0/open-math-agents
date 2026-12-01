import Mathlib

/-! # Composing equal characteristic and mixed characteristic deformations
https://mathoverflow.net/questions/363557

Counterexample on the affine moduli scheme xy = 0 over the integers. -/
namespace OMA.S_mo_363557

structure Point (R : Type*) [CommRing R] where
  x : R
  y : R
  rel : x * y = 0

def Point.map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : Point R) : Point S :=
  ⟨f a.x, f a.y, by rw [← map_mul, a.rel, map_zero]⟩

theorem main : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] [CharP k p],
    ∃ (A : Point k) (B : Point (PowerSeries k)) (C : Point (WittVector p k)),
      B.map PowerSeries.constantCoeff = A ∧ C.map WittVector.constantCoeff = A ∧
      ¬ ∃ D : Point (PowerSeries (WittVector p k)),
        D.map (PowerSeries.map WittVector.constantCoeff) = B ∧ D.map PowerSeries.constantCoeff = C := by sorry

end OMA.S_mo_363557
