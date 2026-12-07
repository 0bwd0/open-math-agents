import OMAReductions.R_Erdos672_erdos_672_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos672_erdos_672_R1_H2_R1.H2 := by
  intro m p hm h
  refine ⟨m.factorization.prod (fun r e => r ^ (e / p)), ?_⟩
  rw [Finsupp.prod, ← Finset.prod_pow]
  conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hm]
  rw [Finsupp.prod]
  apply Finset.prod_congr rfl
  intro r hr
  have hr' : r ∈ m.primeFactors := by rwa [← Nat.support_factorization]
  rw [← pow_mul, Nat.div_mul_cancel (h r hr')]
