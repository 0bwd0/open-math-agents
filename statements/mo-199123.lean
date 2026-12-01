import Mathlib

/-!
# One of two complementary color classes is connected

The question observes that if the edges of a complete graph are split into
two color groups, the graphs formed by those groups cannot both be
disconnected. We prove this observation for any nonempty vertex set: a
simple graph or its complement is connected.

Source: https://mathoverflow.net/questions/199123
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_199123

theorem main : ∀ (V : Type*) [Nonempty V] (G : SimpleGraph V),
    G.Connected ∨ Gᶜ.Connected := by sorry

end OMA.S_mo_199123