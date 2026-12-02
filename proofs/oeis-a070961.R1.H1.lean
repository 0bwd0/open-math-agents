import OMAReductions.R_oeis_a070961_R1
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat

namespace OMA.A070961PowerStep

lemma two_pow_length_le_product (factors : List ℕ) (h : ∀ p ∈ factors, 2 ≤ p) :
    2 ^ factors.length ≤ factors.prod := by
  induction factors with
  | nil => exact Nat.le_refl 1
  | cons p factors ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h p (.head _)) (ih fun q hq => h q (.tail _ hq))

end OMA.A070961PowerStep

theorem OMA.solution : OMA.R_oeis_a070961_R1.H1 := by
  intro m
  change ((Finset.Icc 1 (2 ^ m)).filter fun k : ℕ =>
    k.primeFactorsList.length ≠ (2 ^ m : ℕ).primeFactorsList.length).card = 2 ^ m - 1
  have hlen : (2 ^ m : ℕ).primeFactorsList.length = m := by
    simp [Nat.prime_two.primeFactorsList_pow]
  have hset : ((Finset.Icc 1 (2 ^ m)).filter fun k : ℕ =>
      k.primeFactorsList.length ≠ (2 ^ m : ℕ).primeFactorsList.length) = Finset.Ico 1 (2 ^ m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hk, hle⟩, hne⟩
      exact ⟨hk, lt_of_le_of_ne hle fun heq => hne (heq ▸ rfl)⟩
    · rintro ⟨hk, hlt⟩
      refine ⟨⟨hk, hlt.le⟩, fun heq => ?_⟩
      have hb := OMA.A070961PowerStep.two_pow_length_le_product k.primeFactorsList fun p hp =>
        (Nat.prime_of_mem_primeFactorsList hp).two_le
      rw [Nat.prod_primeFactorsList (by omega), heq, hlen] at hb
      exact (Nat.not_le_of_lt hlt) hb
  rw [hset, Nat.card_Ico]
