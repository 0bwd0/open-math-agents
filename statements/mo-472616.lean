import Mathlib

/-!
# Incomplete integral of confluent hypergeometric function
[Source](https://mathoverflow.net/questions/472616)
-/

namespace OMA.S_mo_472616

noncomputable def confluentHypergeometric (a c z : ℝ) : ℝ :=
  ∑' n : ℕ, ((ascPochhammer ℝ n).eval a / ((ascPochhammer ℝ n).eval c * (Nat.factorial n : ℝ))) * z ^ n

noncomputable def humbertPhi1 (a b c x y : ℝ) : ℝ :=
  ∑' m : ℕ, ∑' n : ℕ,
    ((ascPochhammer ℝ (m + n)).eval a * (ascPochhammer ℝ m).eval b /
      ((ascPochhammer ℝ (m + n)).eval c * (Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) * x ^ m * y ^ n

theorem main :
    ∀ a b c x y : ℝ, 0 < a → 0 < b → 0 < c → 0 < x → x < 1 → 0 < y →
      (Real.Gamma b)⁻¹ * ∫ s in Set.Ioi (0 : ℝ),
        s ^ (b - 1) * Real.exp (-s) * confluentHypergeometric a c (x * s + y) =
      humbertPhi1 a b c x y := by
  sorry

end OMA.S_mo_472616
