import Mathlib
/-! # t-analogue of symmetric powers of an additive character
https://mathoverflow.net/questions/201517
-/
namespace OMA.S_mo_201517
noncomputable def symT {K : Type*} [Field K] (f : K → ℂ) (t : ℂ) (x : Kˣ) : ℕ → ℂ
  | 0 => 1
  | n+1 => (n+1 : ℂ)⁻¹ * ∑ k : Fin (n+1), t^k.val * f ((x : K)^(k.val+1)) * symT f t x (n-k.val)
termination_by n => n

def comps : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (List.finRange (n+1)).flatMap fun k => (comps (n-k.val)).map (List.cons (k.val+1))
termination_by n => n

noncomputable def weight (t : ℂ) : List ℕ → ℂ
  | [] => 1
  | k :: ks => ((k + ks.sum : ℕ) : ℂ)⁻¹ * t^(k-1) * weight t ks

def phase {K : Type*} [Field K] (x : Kˣ) (ks : List ℕ) : K := (ks.map fun k => (x : K)^k).sum

/-- Mellin transform in the parameter of the additive character, expressed by an ordinary Gauss sum and multiplicative character values on composition power sums. -/
theorem main : ∀ (K : Type) [Field K] [Fintype K] (ψ : AddChar K ℂ), ψ ≠ 1 → ∀ (χ : MulChar K ℂ), χ ≠ 1 → ∀ (x : Kˣ) (t : ℂ) (n : ℕ),
    (∑ a : K, χ a * symT (ψ.mulShift a) t x n) = gaussSum χ ψ * ((comps n).map fun ks => weight t ks * χ⁻¹ (phase x ks)).sum := by sorry
end OMA.S_mo_201517
