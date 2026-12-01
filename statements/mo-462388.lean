import Mathlib

/-! # Metrisable profinite groups
https://mathoverflow.net/questions/462388

Equip the algebraic dual of the discrete vector space with pointwise convergence.
-/
namespace OMA.S_mo_462388
open TopologicalSpace

theorem main : ∀ (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    (b : Module.Basis ℕ (ZMod p) V),
    letI : TopologicalSpace (ZMod p) := ⊥
    letI : TopologicalSpace (Module.Dual (ZMod p) V) :=
      TopologicalSpace.induced (fun f : Module.Dual (ZMod p) V => (f : V → ZMod p)) inferInstance
    (∃ e : Module.Dual (ZMod p) V ≃ₜ (ℕ → ZMod p), ∀ f i, e f i = f (b i)) ∧
      SeparableSpace (Module.Dual (ZMod p) V) ∧ MetrizableSpace (Module.Dual (ZMod p) V) := by sorry
end OMA.S_mo_462388
