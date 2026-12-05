import OMAStatements.S_oeis_a001338

-- First proof: @sntntHb; shorter proofs: @titoreinaldo, @momiji555.
-- Statement: @ivillar. Falling-factorial recurrence as in oeis-a002104.
open OMA.S_oeis_a001338 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a001338.main := by
  let b (n : ℕ) : ℤ := ∑ k ∈ range n, (k.factorial : ℤ) * (n.choose (k+1) : ℤ)
  let e (n : ℕ) : ℤ := ∑ k ∈ range (n+1), (n.descFactorial k : ℤ)
  have ha (n : ℕ) : a (n+1) = -1+b (n+1) := by
    simp only [a,b,Nat.add_one_ne_zero,if_false]
    congr 1
    rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range]
    simp [Nat.add_comm]
  have hb (n : ℕ) : b (n+1) = b n+e n := by
    unfold b e
    simp only [Nat.choose_succ_succ,Nat.cast_add,mul_add,sum_add_distrib]
    rw [sum_range_succ (fun k => (k.factorial : ℤ)*(n.choose (k+1) : ℤ)) n]
    simp [Nat.descFactorial_eq_factorial_mul_choose,add_comm]
  have he (n : ℕ) : e (n+1) = ((n : ℤ)+1)*e n+1 := by
    dsimp [e]
    rw [sum_range_succ',mul_sum]
    simp only [Nat.descFactorial_zero,Nat.succ_descFactorial_succ,
      Nat.cast_mul,Nat.cast_one,Nat.cast_add,add_comm]
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m,n=m+4 := ⟨n-4,by omega⟩
  rw [show m+4-1=m+3 by omega,show m+4-2=m+2 by omega,show m+4-3=m+1 by omega]
  simp only [ha,hb,he,Nat.cast_add,Nat.cast_ofNat]
  ring
