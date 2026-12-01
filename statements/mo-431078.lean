import Mathlib

/-!
# Injective maps and cancellation by self-maps

The question observes that every injective map is strongly rigid: if
f ∘ h = f, then h is the identity. We prove the stronger set-theoretic
statement that injectivity is equivalent to this cancellation property
when all self-maps h are allowed. The forward direction applies in
particular to the continuous self-maps in the question.

Source: https://mathoverflow.net/questions/431078
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_431078

theorem main : ∀ (X Y : Type*) (f : X → Y), Function.Injective f ↔
    ∀ h : X → X, f ∘ h = f → h = id := by sorry

end OMA.S_mo_431078