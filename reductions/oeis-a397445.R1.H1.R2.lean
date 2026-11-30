import OMAReductions.R_oeis_a397445_R1

/-!
RESEARCH ATTEMPT (local): proposed reduction of the nonvanishing class n ≡ 0 mod 4.
Split off the complete infinite power-of-two family. Its checked proof is prepared separately;
this reduction does not assert that remaining dimensions are solved.
-/

namespace OMA.R_oeis_a397445_R1_H1_R2

open OMA.S_oeis_a397445

/-- Nonvanishing for dimensions 4, 8, 16, ...; the companion proof is kernel-checked. -/
def H1 : Prop := ∀ r : ℕ, 2 ≤ r → (krawtchouk (2^r)).permanent ≠ 0

/-- The remaining positive multiples of four, excluding powers of two. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 0 → 0 < n →
    (∀ r : ℕ, 2 ≤ r → n ≠ 2^r) → (krawtchouk n).permanent ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1.H1 := by
  intro hp hr n hn
  by_cases hz : n=0
  · subst n
    rw [Matrix.permanent_isEmpty]
    decide
  · by_cases hex : ∃ r : ℕ, 2 ≤ r ∧ n=2^r
    · obtain ⟨r, hbound, heq⟩ := hex
      rw [heq]
      exact hp r hbound
    · exact hr n hn (Nat.pos_of_ne_zero hz) (fun r hbound heq => hex ⟨r,hbound,heq⟩)

end OMA.R_oeis_a397445_R1_H1_R2