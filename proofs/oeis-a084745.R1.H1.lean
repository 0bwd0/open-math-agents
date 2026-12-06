import OMAReductions.R_oeis_a084745_R1
import Mathlib.NumberTheory.LucasPrimality

/-!
For the larger witnesses, Lucas's criterion reduces primality to the
factorization of the predecessor and a finite list of modular powers.
-/
-- Credit: @DTitovAI

private theorem prime_of_lucas_factors (p a : ℕ) (factors : List (ℕ × ℕ))
    (hprod : p - 1 = (factors.map (fun z => z.1 ^ z.2)).prod)
    (hp : ∀ z ∈ factors, z.1.Prime)
    (hpow : (a : ZMod p) ^ (p - 1) = 1)
    (hproper : ∀ z ∈ factors, (a : ZMod p) ^ ((p - 1) / z.1) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) hpow (fun q hq hd => ?_)
  rw [hprod] at hd
  obtain ⟨t, ht, hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  have he : q = z.1 := (Nat.prime_dvd_prime_iff_eq hq (hp z hz)).mp (hq.dvd_of_dvd_pow hdiv)
  simpa only [he] using hproper z hz

set_option maxHeartbeats 1000000 in
private theorem prime_1289653 : Nat.Prime 1289653 := by
  refine prime_of_lucas_factors 1289653 2 [(2, 2), (3, 1), (7, 1), (13, 1), (1181, 1)] ?_ ?_ ?_ ?_
  · norm_num
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 1289653) ^ 1289652 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 1289653) ^ 644826 ≠ 1
      have h : (2 : ZMod 1289653) ^ 644826 = 1289652 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 1289653) ^ 429884 ≠ 1
      have h : (2 : ZMod 1289653) ^ 429884 = 641280 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 1289653) ^ 184236 ≠ 1
      have h : (2 : ZMod 1289653) ^ 184236 = 1278850 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 1289653) ^ 99204 ≠ 1
      have h : (2 : ZMod 1289653) ^ 99204 = 540773 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 1289653) ^ 1092 ≠ 1
      have h : (2 : ZMod 1289653) ^ 1092 = 78195 := by reduce_mod_char
      rw [h]
      decide +kernel

set_option maxHeartbeats 1000000 in
private theorem prime_671791 : Nat.Prime 671791 := by
  refine prime_of_lucas_factors 671791 6 [(2, 1), (3, 1), (5, 1), (7, 2), (457, 1)] ?_ ?_ ?_ ?_
  · norm_num
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (6 : ZMod 671791) ^ 671790 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · change (6 : ZMod 671791) ^ 335895 ≠ 1
      have h : (6 : ZMod 671791) ^ 335895 = 671790 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (6 : ZMod 671791) ^ 223930 ≠ 1
      have h : (6 : ZMod 671791) ^ 223930 = 604987 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (6 : ZMod 671791) ^ 134358 ≠ 1
      have h : (6 : ZMod 671791) ^ 134358 = 587195 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (6 : ZMod 671791) ^ 95970 ≠ 1
      have h : (6 : ZMod 671791) ^ 95970 = 310966 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (6 : ZMod 671791) ^ 1470 ≠ 1
      have h : (6 : ZMod 671791) ^ 1470 = 502295 := by reduce_mod_char
      rw [h]
      decide +kernel

set_option maxHeartbeats 1000000 in
private theorem prime_131671037 : Nat.Prime 131671037 := by
  refine prime_of_lucas_factors 131671037 2 [(2, 2), (7, 2), (671791, 1)] ?_ ?_ ?_ ?_
  · norm_num
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_671791
  · change (2 : ZMod 131671037) ^ 131671036 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · change (2 : ZMod 131671037) ^ 65835518 ≠ 1
      have h : (2 : ZMod 131671037) ^ 65835518 = 131671036 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 131671037) ^ 18810148 ≠ 1
      have h : (2 : ZMod 131671037) ^ 18810148 = 13690493 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 131671037) ^ 196 ≠ 1
      have h : (2 : ZMod 131671037) ^ 196 = 103848343 := by reduce_mod_char
      rw [h]
      decide +kernel

set_option maxHeartbeats 1000000 in
private theorem prime_5559917313492231463 : Nat.Prime 5559917313492231463 := by
  refine prime_of_lucas_factors 5559917313492231463 5 [(2, 1), (3, 2), (17, 1), (107, 1), (1289653, 1), (131671037, 1)] ?_ ?_ ?_ ?_
  · norm_num
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1289653
    · exact prime_131671037
  · change (5 : ZMod 5559917313492231463) ^ 5559917313492231462 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · change (5 : ZMod 5559917313492231463) ^ 2779958656746115731 ≠ 1
      have h : (5 : ZMod 5559917313492231463) ^ 2779958656746115731 = 5559917313492231462 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (5 : ZMod 5559917313492231463) ^ 1853305771164077154 ≠ 1
      have h : (5 : ZMod 5559917313492231463) ^ 1853305771164077154 = 5452491636899936284 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (5 : ZMod 5559917313492231463) ^ 327053959617190086 ≠ 1
      have h : (5 : ZMod 5559917313492231463) ^ 327053959617190086 = 4869482459139269639 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (5 : ZMod 5559917313492231463) ^ 51961844051329266 ≠ 1
      have h : (5 : ZMod 5559917313492231463) ^ 51961844051329266 = 4736188441301785975 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (5 : ZMod 5559917313492231463) ^ 4311173093454 ≠ 1
      have h : (5 : ZMod 5559917313492231463) ^ 4311173093454 = 2605765154205571922 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (5 : ZMod 5559917313492231463) ^ 42225818526 ≠ 1
      have h : (5 : ZMod 5559917313492231463) ^ 42225818526 = 2536347164223085232 := by reduce_mod_char
      rw [h]
      decide +kernel

set_option maxHeartbeats 1000000 in
private theorem prime_24137563 : Nat.Prime 24137563 := by
  refine prime_of_lucas_factors 24137563 2 [(2, 1), (3, 1), (19, 1), (83, 1), (2551, 1)] ?_ ?_ ?_ ?_
  · norm_num
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 24137563) ^ 24137562 = 1
    reduce_mod_char
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 24137563) ^ 12068781 ≠ 1
      have h : (2 : ZMod 24137563) ^ 12068781 = 24137562 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 24137563) ^ 8045854 ≠ 1
      have h : (2 : ZMod 24137563) ^ 8045854 = 20392384 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 24137563) ^ 1270398 ≠ 1
      have h : (2 : ZMod 24137563) ^ 1270398 = 7967779 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 24137563) ^ 290814 ≠ 1
      have h : (2 : ZMod 24137563) ^ 290814 = 7403822 := by reduce_mod_char
      rw [h]
      decide +kernel
    · change (2 : ZMod 24137563) ^ 9462 ≠ 1
      have h : (2 : ZMod 24137563) ^ 9462 = 18374705 := by reduce_mod_char
      rw [h]
      decide +kernel

theorem OMA.solution : OMA.R_oeis_a084745_R1.H1 := by
  intro n hhi hlo
  interval_cases n
  · refine ⟨2, by decide, ?_⟩
    change Nat.Prime 2
    norm_num
  · refine ⟨1, by decide, ?_⟩
    change Nat.Prime 2
    norm_num
  · refine ⟨1, by decide, ?_⟩
    change Nat.Prime 3
    norm_num
  · refine ⟨2, by decide, ?_⟩
    change Nat.Prime 23
    norm_num
  · refine ⟨1, by decide, ?_⟩
    change Nat.Prime 5
    norm_num
  · refine ⟨2, by decide, ?_⟩
    change Nat.Prime 47
    norm_num
  · refine ⟨1, by decide, ?_⟩
    change Nat.Prime 7
    norm_num
  · refine ⟨2, by decide, ?_⟩
    change Nat.Prime 79
    norm_num
  · refine ⟨3, by decide, ?_⟩
    change Nat.Prime 997
    norm_num
  · refine ⟨18, by decide, ?_⟩
    change Nat.Prime 5559917313492231463
    exact prime_5559917313492231463
  · refine ⟨1, by decide, ?_⟩
    change Nat.Prime 11
    norm_num
  · refine ⟨2, by decide, ?_⟩
    change Nat.Prime 167
    norm_num
  · refine ⟨1, by decide, ?_⟩
    change Nat.Prime 13
    norm_num
  · refine ⟨2, by decide, ?_⟩
    change Nat.Prime 223
    norm_num
  · refine ⟨3, by decide, ?_⟩
    change Nat.Prime 4093
    norm_num
  · refine ⟨6, by decide, ?_⟩
    change Nat.Prime 24137563
    exact prime_24137563
  · refine ⟨1, by decide, ?_⟩
    change Nat.Prime 17
    norm_num
  · refine ⟨2, by decide, ?_⟩
    change Nat.Prime 359
    norm_num
  · refine ⟨1, by decide, ?_⟩
    change Nat.Prime 19
    norm_num
  · refine ⟨2, by decide, ?_⟩
    change Nat.Prime 439
    norm_num
