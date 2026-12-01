import OMAStatements.S_mo_338182
import Mathlib
open Finset OMA.S_mo_338182

theorem OMA.solution : type_of% @OMA.S_mo_338182.main := by
  intro n hn _ hp
  have h0 : n ≠ 0 := by omega
  let p := gpf n
  have hmax : p = n.primeFactors.max' (Nat.nonempty_primeFactors.mpr hn) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      exact Finset.le_max' _ _ ha
    · exact Finset.le_sup (f := id) (Finset.max'_mem _ _)
  have hm : p ∈ n.primeFactors := hmax ▸ Finset.max'_mem _ _
  have hprime := Nat.prime_of_mem_primeFactors hm
  let s := n.divisors.filter (· < p)
  change 1 + _ ≤ ∑ d ∈ s, d ∧ (∑ d ∈ s, d) * _ ≤ _
  constructor
  · let t := n.primeFactors.erase p
    have ht : 1 ∉ t := by
      intro h
      exact Nat.not_prime_one (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp h).2)
    have hsub : insert 1 t ⊆ s := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr h0, hprime.one_lt⟩
      · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hmem,h0⟩, lt_of_le_of_ne (Finset.le_sup (f := id) hmem) hne⟩
    simpa [Finset.sum_insert ht, t, p] using (Finset.sum_le_sum_of_subset_of_nonneg (f := id) hsub (by intros; omega))
  · let m := n / p ^ n.factorization p
    have hfac : p ^ n.factorization p * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
    have hcop : p.Coprime m := Nat.coprime_ordCompl hprime h0
    have hm0 : m ≠ 0 := by
      intro h
      apply h0
      simpa [h] using hfac.symm
    have hs : s ⊆ m.divisors := by
      intro d hd
      obtain ⟨hdv,hlt⟩ := Finset.mem_filter.mp hd
      have hdpos := Nat.pos_of_mem_divisors hdv
      have hc : p.Coprime d := hprime.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hdpos h))
      apply Nat.mem_divisors.mpr
      refine ⟨?_,hm0⟩
      apply (hc.pow_left _).symm.dvd_of_dvd_mul_left
      rw [hfac]
      exact (Nat.mem_divisors.mp hdv).1
    have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hs (by intros; omega)
    have heq := Nat.Coprime.sum_divisors_mul (hcop.pow_left (n.factorization p))
    rw [hfac, (Nat.perfect_iff_sum_divisors_eq_two_mul hp.2).mp hp,
      Nat.sum_divisors_prime_pow hprime] at heq
    rw [heq, Nat.mul_comm (∑ d ∈ s, d)]
    exact Nat.mul_le_mul_left _ hb
