import Mathlib
/-! # On norms of Boolean functions
https://mathoverflow.net/questions/360297
-/
namespace OMA.S_mo_360297

/-- Binary encoding of the points of the n-cube. -/
abbrev Cube (n : ℕ) := Fin (2^n)

/-- The unnormalized Walsh sum, with `true` representing the sign `-1`. -/
def walshSum {n : ℕ} (f : Cube n → Bool) (x : Cube n) : ℤ :=
  ∑ y : Cube n, (-1 : ℤ) ^ ((∑ i ∈ Finset.range n, if x.val.testBit i && y.val.testBit i then 1 else 0) + (f y).toNat)

noncomputable def W {n : ℕ} (f : Cube n → Bool) : ℝ :=
  ((∑ x, |walshSum f x| : ℤ) : ℝ) / (2:ℝ)^n

def differences {n : ℕ} (f h : Cube n → Bool) :=
  Finset.univ.filter (fun x => f x ≠ h x)

theorem main : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 0 < n → ∀ (f : Cube n → Bool),
    (∃ g : Cube n → Bool, W f < W g) → ∀ δ ε : ℝ, W f = δ * Real.sqrt (2^n) →
    0 < ε → ε ≤ 1 - δ → ∃ h, ((differences f h).card : ℝ) ≤ ε * 2^n ∧
      W f + c * ε * Real.sqrt (2^n) ≤ W h := by sorry
end OMA.S_mo_360297
