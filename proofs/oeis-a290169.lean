import OMAStatements.S_oeis_a290169
import Mathlib

namespace OMA.A290169Disproof

open OMA.S_oeis_a290169

private lemma prime_8191 : Nat.Prime 8191 := by norm_num

private lemma prime_293 : Nat.Prime 293 := by norm_num

private lemma prime_1933 : Nat.Prime 1933 := by norm_num

private lemma sort_eq (s : Finset ℕ) (l : List ℕ)
    (hnd : l.Nodup) (hsort : l.Pairwise (· ≤ ·))
    (hmem : ∀ x, x ∈ s ↔ x ∈ l) : s.sort (· ≤ ·) = l := by
  apply List.Perm.eq_of_pairwise' (s.pairwise_sort (· ≤ ·)) hsort
  rw [List.perm_ext_iff_of_nodup (s.sort_nodup _) hnd]
  intro x
  rw [Finset.mem_sort, hmem]

private lemma divisors_4096 :
    Nat.divisors 4096 = {1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096} := by
  have hpow : (4096 : ℕ) = 2 ^ 12 := by norm_num
  rw [hpow, Nat.divisors_prime_pow Nat.prime_two]
  decide

private lemma sigma_4096 : ArithmeticFunction.sigma 1 4096 = 8191 := by
  rw [ArithmeticFunction.sigma_apply, divisors_4096]
  decide

private lemma sigma_8191 : ArithmeticFunction.sigma 1 8191 = 8192 := by
  rw [ArithmeticFunction.sigma_apply, prime_8191.divisors]
  decide

private lemma superperfect_4096 :
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 4096) = 2 * 4096 := by
  rw [sigma_4096, sigma_8191]

private lemma divList_4096 :
    divList 4096 = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] := by
  unfold divList
  rw [divisors_4096]
  exact sort_eq _ _ (by decide) (by decide) (by intro x; simp)

private lemma card_divisors_4096 : (Nat.divisors 4096).card = 13 := by
  rw [divisors_4096]
  decide

private lemma divisors_800 :
    Nat.divisors 800 =
      {1, 2, 4, 5, 8, 10, 16, 20, 25, 32, 40, 50, 80, 100, 160, 200, 400, 800} := by
  ext d
  simp only [Nat.mem_divisors, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hd
    rw [show (800 : ℕ) = 2 ^ 5 * 5 ^ 2 by norm_num] at hd
    obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
    rw [Nat.dvd_prime_pow Nat.prime_two] at hu
    rw [Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)] at hv
    obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hv
    interval_cases a <;> interval_cases b <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num

private lemma divList_800 :
    divList 800 =
      [1, 2, 4, 5, 8, 10, 16, 20, 25, 32, 40, 50, 80, 100, 160, 200, 400, 800] := by
  unfold divList
  rw [divisors_800]
  exact sort_eq _ _ (by decide) (by decide) (by intro x; simp)

private lemma good_13_800 : Good 13 800 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [divisors_800]; decide
  · unfold sumFirst; rw [divList_800]; simpa using prime_293
  · unfold sumLast; rw [divList_800]; simpa using prime_1933

theorem refutation : ¬ (type_of% @OMA.S_oeis_a290169.main) := by
  intro h
  obtain ⟨n, hn2, hterm, heq⟩ := h 4096 (by norm_num) superperfect_4096
  have hn_le : n ≤ 13 := by
    have h1 := hterm.1.1
    rw [card_divisors_4096] at h1
    exact h1
  have hn13 : n = 13 := by
    unfold sumFirst sumLast at heq
    rw [divList_4096] at heq
    interval_cases n <;> simp_all
  subst hn13
  have hle : 4096 ≤ 800 := hterm.2 good_13_800
  omega

end OMA.A290169Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290169.main) :=
  OMA.A290169Disproof.refutation
