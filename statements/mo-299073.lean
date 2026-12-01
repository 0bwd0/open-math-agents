import Mathlib
/-! # Sieving the values of an arithmetic sequence which is infinitely many times 1
https://mathoverflow.net/questions/299073

Sharpness of the trivial bounds: at every cutoff the sifted index set can be prescribed arbitrarily. -/
namespace OMA.S_mo_299073

def sieveProduct (y : ℕ) : ℕ := ∏ p ∈ (Finset.range (y+1)).filter Nat.Prime, p

theorem main : ∀ x y : ℕ, 2 ≤ y → y < x → ∀ s : Finset ℕ, s ⊆ Finset.Icc 1 x →
  ∃ a : ℕ → ℕ, (∀ n, 0 < a n) ∧ (∀ N, ∃ n > N, a n = 1) ∧
    (∀ N, ∃ n > N, 1 < a n) ∧
    (Finset.Icc 1 x).filter (fun n => 1 < a n ∧ Nat.Coprime (a n) (sieveProduct y)) = s := by sorry
end OMA.S_mo_299073
