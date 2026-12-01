import Mathlib

/-!
# Binary points on the affine line through two binary vectors

For two distinct binary vectors, the only binary vectors on their affine
line are the two endpoints. Thus, in the N=2 case of the question,
membership is decided by comparing the input to those endpoints.

Source: https://mathoverflow.net/questions/134092
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_134092

def Binary {ι : Type*} (v : ι → ℝ) : Prop := ∀ i, v i = 0 ∨ v i = 1

theorem main : ∀ (ι : Type*) (a b x : ι → ℝ), Binary a → Binary b → Binary x → a ≠ b →
    ((∃ t : ℝ, ∀ i, x i = (1-t)*a i + t*b i) ↔ x = a ∨ x = b) := by sorry

end OMA.S_mo_134092