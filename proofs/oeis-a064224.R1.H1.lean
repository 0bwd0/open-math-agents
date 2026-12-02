import OMAReductions.R_oeis_a064224_R1

-- Step oeis-a064224.R1.H1: hypothesis H1 of reduction oeis-a064224.R1
-- H1 := ∀ x y : ℕ, 1 < x → 1 < y → x * (x + 1) ≠ ∏ i ∈ Finset.range 4, (y + i)
-- Proof: y(y+1)(y+2)(y+3) + 1 = Z^2 with Z = y^2+3y+1, while x^2 < x(x+1)+1 < (x+1)^2.

theorem OMA.solution : OMA.R_oeis_a064224_R1.H1 := by
  intro x y hx hy h
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at h
  have hZ : x * (x + 1) + 1 = (y ^ 2 + 3 * y + 1) * (y ^ 2 + 3 * y + 1) := by
    rw [h]; ring
  rcases Nat.lt_or_ge x (y ^ 2 + 3 * y + 1) with hlt | hge
  · have h1 : x + 1 ≤ y ^ 2 + 3 * y + 1 := hlt
    have := Nat.mul_le_mul h1 h1
    nlinarith
  · have := Nat.mul_le_mul hge hge
    nlinarith
