import Mathlib
/-! # Skew group algebra of semi-simple algebra by C₂ in characteristic 2
https://mathoverflow.net/questions/488064

The remaining simple-block case: the skew group algebra for an involution moving a
central element is simple. We specify the algebra by the usual crossed relations and
unique two-coefficient normal form.
-/
namespace OMA.S_mo_488064
structure SkewPresentation {k B S : Type*} [Field k] [Ring B] [Ring S]
    [Algebra k B] [Algebra k S] (σ : B ≃ₐ[k] B) where
  i : B →ₐ[k] S
  g : S
  sq : g * g = 1
  twist : ∀ b, g * i b = i (σ b) * g
  normal : Function.Bijective (fun p : B × B => i p.1 + i p.2 * g)

theorem main : ∀ (k B S : Type*) [Field k] [CharP k 2] [Ring B] [Algebra k B]
    [FiniteDimensional k B] [IsSimpleRing B] [Ring S] [Algebra k S]
    (σ : B ≃ₐ[k] B), Function.Involutive σ →
    (∃ z ∈ Subring.center B, σ z ≠ z) → SkewPresentation (S := S) σ → IsSimpleRing S := by sorry
end OMA.S_mo_488064
