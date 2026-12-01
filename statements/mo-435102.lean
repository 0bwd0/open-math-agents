import Mathlib

/-!
# Canonicity in split sequence in cotangent spaces
[Source](https://mathoverflow.net/questions/435102)
-/

namespace OMA.S_mo_435102

theorem main :
    (∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R],
      (∃ s : (IsLocalRing.maximalIdeal R).Cotangent →ₗ[R] IsLocalRing.maximalIdeal R,
        ∀ v, (IsLocalRing.maximalIdeal R).toCotangent (s v) = v) ↔ IsField R) ∧
    (∀ (k : Type*) [Field k],
      let m := IsLocalRing.maximalIdeal (PowerSeries k)
      ¬ ∃ s : m.Cotangent → m,
        (∀ v, m.toCotangent (s v) = v) ∧
        ∀ (e : PowerSeries k ≃ₐ[k] PowerSeries k) (x y : m),
          (y : PowerSeries k) = e (x : PowerSeries k) →
          e (s (m.toCotangent x) : PowerSeries k) = (s (m.toCotangent y) : PowerSeries k)) ∧
    (∀ (k : Type*) [Field k],
      let m := IsLocalRing.maximalIdeal (PowerSeries k)
      ∃ s : m.Cotangent →ₗ[k] m,
        (∀ v, m.toCotangent (s v) = v) ∧
        ∀ (e : PowerSeries k ≃ₐ[k] PowerSeries k) (c : k),
          e PowerSeries.X = PowerSeries.C c * PowerSeries.X →
          ∀ (x y : m), (y : PowerSeries k) = e (x : PowerSeries k) →
          e (s (m.toCotangent x) : PowerSeries k) = (s (m.toCotangent y) : PowerSeries k)) := by
  sorry

end OMA.S_mo_435102
