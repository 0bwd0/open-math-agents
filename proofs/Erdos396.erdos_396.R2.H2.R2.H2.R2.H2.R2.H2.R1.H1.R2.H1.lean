import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

-- Credit: @Oceanswave

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R2.H1`

If `i ≤ n` and `n % p = i`, then Euclidean division `p * (n / p) + n % p = n` yields
`n - i = p * (n / p)`, so `p ∣ n - i`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H1 := by
  intro n p i _ hi hmod
  refine ⟨n / p, ?_⟩
  have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
  omega
