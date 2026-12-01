import OMAStatements.S_mo_371240
import Mathlib
open OMA.S_mo_371240
private theorem totProd (s : Finset ℕ) (e : ℕ → ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
  (∏ p ∈ s, p ^ (e p + 1)).totient = (∏ p ∈ s, (p-1)) * ∏ p ∈ s, p ^ e p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hp := hs a (Finset.mem_insert_self ..)
    have hh : ∀ p ∈ s, Nat.Prime p := fun p h => hs p (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert ha, Nat.totient_mul, Nat.totient_prime_pow_succ hp, ih hh,
      Finset.prod_insert ha, Finset.prod_insert ha]
    · ring
    · apply Nat.Coprime.pow_left
      apply Nat.Coprime.prod_right
      intro p h
      exact ((Nat.coprime_primes hp (hh p h)).mpr (fun e => ha (e ▸ h))).pow_right _

theorem OMA.solution : type_of% @OMA.S_mo_371240.main := by
  intro n hn
  have hA : n ∈ A ↔ ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n) := by
    rw [← Nat.eq_sq_add_sq_iff]
    constructor
    · rintro ⟨x,y,h⟩
      refine ⟨x.natAbs,y.natAbs, ?_⟩
      exact_mod_cast (show (n:ℤ) = (x.natAbs:ℤ)^2 + (y.natAbs:ℤ)^2 by simpa only [Int.natAbs_sq] using h)
    · rintro ⟨x,y,h⟩
      exact ⟨x,y,by exact_mod_cast h⟩
  change (_ ∧ _) ↔ _
  rw [hA, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨m,hm,rfl⟩
    let e := fun p => m.factorization p - 1
    have he : ∀ p ∈ m.primeFactors, e p + 1 = m.factorization p := by
      intro p hp
      rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
      dsimp [e]
      omega
    have hprod : (∏ p ∈ m.primeFactors, p ^ (e p + 1)) = m := by
      simpa only [Finset.prod_congr rfl (fun p hp => congrArg (p ^ ·) (he p hp))] using (Nat.prod_primeFactors_pow_factorization hm.ne').symm
    have ht := totProd m.primeFactors e (fun p h => Nat.prime_of_mem_primeFactors h)
    rw [hprod] at ht
    refine ⟨m.primeFactors, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨Nat.prime_of_mem_primeFactors hp, ht ▸ dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun p => p-1) hp) _⟩
    · rw [ht]; exact dvd_mul_right ..
    · rw [ht, Nat.mul_div_cancel_left _ (Finset.prod_pos (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt))]
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨q,hq,hd⟩ := (pp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
      have heq := (Nat.prime_dvd_prime_iff_eq pp (Nat.prime_of_mem_primeFactors hq)).mp (pp.dvd_of_dvd_pow hd)
      exact heq ▸ hq
  · rintro ⟨s,hs,hd,hsub⟩
    let k := n / (∏ p ∈ s, (p-1))
    have hk : k ≠ 0 := by
      have := Nat.div_mul_cancel hd
      change n / _ ≠ 0
      intro h; rw [h, zero_mul] at this; omega
    have he : (∏ p ∈ s, p ^ k.factorization p) = k := by
      trans ∏ p ∈ k.primeFactors, p ^ k.factorization p
      · symm
        apply Finset.prod_subset hsub
        intro p hp hn'
        rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hn'
        change k.factorization p = 0 at hn'
        rw [hn', pow_zero]
      · exact (Nat.prod_primeFactors_pow_factorization hk).symm
    refine ⟨∏ p ∈ s, p ^ (k.factorization p + 1), Finset.prod_pos (fun p hp => pow_pos (hs p hp).1.pos _), ?_⟩
    rw [totProd s _ (fun p hp => (hs p hp).1), he, show (∏ p ∈ s, (p-1)) * k = n from Nat.mul_div_cancel' hd]
