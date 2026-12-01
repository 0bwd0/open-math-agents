import Mathlib
/-! # Products of manifolds and locally ringed spaces coincide?
https://mathoverflow.net/questions/403114

Stalk comparison for the two real lines at the origin. In the locally ringed
fiber product the stalk is the tensor product of the smooth one-variable germ
rings localized at the kernel of evaluation at the origin. Its elements thus
map to fractions of finite separated sums, with denominator nonzero there.
-/
namespace OMA.S_mo_403114
open scoped ContDiff Topology

def sep (n : ℕ) (a b : Fin n → ℝ → ℝ) (x y : ℝ) : ℝ := ∑ i, a i x * b i y

def smoothFactors (n : ℕ) (a : Fin n → ℝ → ℝ) : Prop := ∀ i, ContDiffAt ℝ ∞ (a i) 0

theorem main : ∃ F : ℝ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ ¬ ∃ (n m : ℕ)
    (a b : Fin n → ℝ → ℝ) (c d : Fin m → ℝ → ℝ),
    smoothFactors n a ∧ smoothFactors n b ∧ smoothFactors m c ∧ smoothFactors m d ∧
    sep m c d 0 0 ≠ 0 ∧ ∀ᶠ p in 𝓝 ((0,0) : ℝ × ℝ),
      F p * sep m c d p.1 p.2 = sep n a b p.1 p.2 := by sorry
end OMA.S_mo_403114
