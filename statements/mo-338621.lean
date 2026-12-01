import Mathlib
/-! # Transform of a two-term vector convolution
For two vectors in each input sequence, the transform of their (untruncated)
outer-product convolution is the outer product of their transforms, entrywise.
The identity holds at any complex frequency, including every DFT frequency.
Source: https://mathoverflow.net/questions/338621
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_338621
theorem main : ∀ (d : ℕ) (u₀ u₁ v₀ v₁ : Fin d → ℂ) (w : ℂ) (i j : Fin d),
  u₀ i*v₀ j + (u₀ i*v₁ j+u₁ i*v₀ j)*w + (u₁ i*v₁ j)*w^2 =
    (u₀ i+u₁ i*w)*(v₀ j+v₁ j*w) := by sorry
end OMA.S_mo_338621