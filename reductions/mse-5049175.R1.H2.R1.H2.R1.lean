import OMAReductions.R_mse_5049175_R1_H2_R1

-- Credit: @thesky1231
/-!
# Finite exceptional partners and the fourth, fifth and seventh powers

For minima four and five the remaining irreducible quadratic factor has
a positive root. A uniform zero-free interval for higher power sums
excludes this factor. For every fixed larger degree the residual task is to
classify a finite list of possible nonstandard common-root partners.
The quantitative complex estimate also excludes all distinct partners of degree seven.
-/

namespace OMA.R_mse_5049175_R1_H2_R1_H2_R1

open OMA.S_mse_5049175

/-- The gcd upper bound with one index equal to 4 or 5. -/
def H1 : Prop := ∀ n m : ℕ, (min n m = 4 ∨ min n m = 5) → n ≠ m →
    gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

/-- For each fixed exponent the list of partners sharing a nonstandard root is finite.
Every partner outside this list already has the required gcd upper bound. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ∃ S : Finset ℕ,
    (∀ k : ℕ, k ∈ S ↔ ∃ z : ℂ, z ∉ ({0, -1, -1/2} : Set ℂ) ∧
        ((f n).map (algebraMap ℚ ℂ)).IsRoot z ∧ ((f k).map (algebraMap ℚ ℂ)).IsRoot z) ∧
    (∀ m : ℕ, 5 < n → 5 < m → n ≠ m → (n = 7 ∨ m = 7) → m ∉ S) ∧
    ∀ m : ℕ, 1 < m → m ∉ S → gcd (f n) (f m) ∣
      (if Odd n ∧ Odd m then f 3 else if Even n ∧ Even m then f 2 else f 1)

/-- For indices at least six, classify the members of each finite exceptional list.
The seventh exponent is settled. The diagonal and the pair {9,10} are allowed. -/
def H3 : Prop := ∀ n : ℕ, 5 < n → n ≠ 7 → ∀ S : Finset ℕ,
    (∀ k : ℕ, k ∈ S ↔ ∃ z : ℂ, z ∉ ({0, -1, -1/2} : Set ℂ) ∧
        ((f n).map (algebraMap ℚ ℂ)).IsRoot z ∧ ((f k).map (algebraMap ℚ ℂ)).IsRoot z) →
    ∀ m ∈ S, 5 < m → m ≠ 7 → m = n ∨ (n = 9 ∧ m = 10) ∨ (n = 10 ∧ m = 9)

theorem main : H1 → H2 → H3 → OMA.R_mse_5049175_R1_H2_R1.H2 := by
  intro low finite lists n m hn hm hne h9 h10
  by_cases h : min n m = 4 ∨ min n m = 5
  · exact low n m h hne
  · obtain ⟨S, hS, seven, hgood⟩ := finite n (by omega)
    apply hgood m (by omega)
    intro hmem
    have hseven : ¬ (n = 7 ∨ m = 7) :=
      fun he => seven m (by omega) (by omega) hne he hmem
    rcases lists n (by omega) (by tauto) S hS m hmem (by omega) (by tauto) with e | e | e
    · exact hne e.symm
    · exact h9 e
    · exact h10 e

end OMA.R_mse_5049175_R1_H2_R1_H2_R1
