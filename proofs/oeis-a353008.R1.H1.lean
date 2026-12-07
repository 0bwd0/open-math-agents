import OMAReductions.R_oeis_a353008_R1
import Mathlib

-- Step oeis-a353008.R1.H1: hypothesis H1 of reduction oeis-a353008.R1
-- Credit: @YevhenDiachenko0
-- For each 1 ≤ n ≤ 32 an explicit k (not necessarily the least one) with τ(k² + 1) = 2n:
-- k² + 1 is written as a product of distinct prime powers, τ is the product of (exponent + 1),
-- and the large prime factors (up to 23 digits) carry Lucas (Pratt) certificates checked with
-- `reduce_mod_char`. The witnesses for n = 11, 13, 17, 19, 22, 23, 26, 29, 31 have the shape
-- k² + 1 = 5^e * s or 2 * 5^e * s with s prime (k a lift of √-1 modulo 5^e), as suggested by the
-- reduction's docstring by @perturbedmuffin.

namespace OMA.K1A353008
open OMA.S_oeis_a353008

/-- A prime dividing `∏ q_i ^ e_i` (all `q_i` prime) is one of the `q_i`. -/
theorem cover (F : List (ℕ × ℕ)) (hF : ∀ x ∈ F, x.1.Prime) :
    ∀ q, q.Prime → q ∣ (F.map fun x : ℕ × ℕ => x.1 ^ x.2).prod → q ∈ F.map Prod.fst := by
  induction F with
  | nil => intro q hq hd; simp at hd; exact absurd hd hq.ne_one
  | cons x F ih =>
    intro q hq hd
    simp only [List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hq (hF x (by simp))).mp (hq.dvd_of_dvd_pow h)
      simp [this]
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hF y (List.mem_cons_of_mem _ hy)) q hq h)

/-- Lucas (Pratt) primality certificate with the factorization of `p - 1` given as a list. -/
theorem lucas (p a : ℕ) (F : List (ℕ × ℕ)) (hF : ∀ x ∈ F, x.1.Prime)
    (hp : p - 1 = (F.map fun x : ℕ × ℕ => x.1 ^ x.2).prod)
    (h1 : (a : ZMod p) ^ (p - 1) = 1)
    (h2 : ∀ q ∈ F.map Prod.fst, (a : ZMod p) ^ ((p - 1) / q) ≠ 1) : p.Prime :=
  lucas_primality p a h1 (fun q hq hd => h2 q (cover F hF q hq (hp ▸ hd)))

/-- The number of divisors of `∏ q_i ^ e_i` (distinct primes `q_i`) is `∏ (e_i + 1)`. -/
theorem card_div (F : List (ℕ × ℕ)) (hF : ∀ x ∈ F, x.1.Prime) (hnd : (F.map Prod.fst).Nodup) :
    ((F.map fun x : ℕ × ℕ => x.1 ^ x.2).prod).divisors.card = (F.map fun x : ℕ × ℕ => x.2 + 1).prod := by
  induction F with
  | nil => simp
  | cons x F ih =>
    simp only [List.map_cons, List.prod_cons, List.nodup_cons, List.mem_map] at hnd ⊢
    have hx : x.1.Prime := hF x (by simp)
    have hF' : ∀ y ∈ F, y.1.Prime := fun y hy => hF y (List.mem_cons_of_mem _ hy)
    have hcop : Nat.Coprime (x.1 ^ x.2) (F.map fun x : ℕ × ℕ => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      have hne : x.1 ≠ y.1 := fun h => hnd.1 ⟨y, hy, h.symm⟩
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hx (hF' y hy)).mpr hne)
    rw [Nat.Coprime.card_divisors_mul hcop, ih hF' hnd.2, Nat.divisors_prime_pow hx,
      Finset.card_map, Finset.card_range]

theorem p25904621 : Nat.Prime 25904621 :=
  lucas 25904621 2 [(2, 2), (5, 1), (7, 1), (41, 1), (4513, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p13751767793 : Nat.Prime 13751767793 :=
  lucas 13751767793 3 [(2, 4), (7, 1), (8219, 1), (14939, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p426984770981 : Nat.Prime 426984770981 :=
  lucas 426984770981 2 [(2, 2), (5, 1), (23, 1), (709, 1), (1309207, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p33055551181 : Nat.Prime 33055551181 :=
  lucas 33055551181 6 [(2, 2), (3, 2), (5, 1), (211, 1), (870341, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p361644277 : Nat.Prime 361644277 :=
  lucas 361644277 2 [(2, 2), (3, 1), (7, 1), (43, 1), (59, 1), (1697, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p191126551339456157 : Nat.Prime 191126551339456157 :=
  lucas 191126551339456157 2 [(2, 2), (127, 1), (227, 1), (4583, 1), (361644277, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact p361644277 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p3685718093 : Nat.Prime 3685718093 :=
  lucas 3685718093 2 [(2, 2), (7, 1), (31, 1), (1987, 1), (2137, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p27872233 : Nat.Prime 27872233 :=
  lucas 27872233 5 [(2, 3), (3, 1), (1161343, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p167233399 : Nat.Prime 167233399 :=
  lucas 167233399 11 [(2, 1), (3, 1), (27872233, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact p27872233 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p4013601577 : Nat.Prime 4013601577 :=
  lucas 4013601577 7 [(2, 3), (3, 1), (167233399, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact p167233399 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p64217625233 : Nat.Prime 64217625233 :=
  lucas 64217625233 3 [(2, 4), (4013601577, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact p4013601577 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p265604097963689 : Nat.Prime 265604097963689 :=
  lucas 265604097963689 3 [(2, 3), (11, 1), (47, 1), (64217625233, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact p64217625233 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p25922377757073309993713 : Nat.Prime 25922377757073309993713 :=
  lucas 25922377757073309993713 3 [(2, 4), (7, 2), (11, 1), (11317, 1), (265604097963689, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact p265604097963689 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p19492072997 : Nat.Prime 19492072997 :=
  lucas 19492072997 2 [(2, 2), (11, 1), (12841, 1), (34499, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p10642671856363 : Nat.Prime 10642671856363 :=
  lucas 10642671856363 2 [(2, 1), (3, 1), (7, 1), (13, 1), (19492072997, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | exact p19492072997 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p90845846965914569 : Nat.Prime 90845846965914569 :=
  lucas 90845846965914569 3 [(2, 3), (11, 1), (97, 1), (10642671856363, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact p10642671856363 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem p6416623862896477837609 : Nat.Prime 6416623862896477837609 :=
  lucas 6416623862896477837609 11 [(2, 3), (3, 4), (109, 1), (90845846965914569, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | exact p90845846965914569 | norm_num) (by norm_num)
    (by norm_num; reduce_mod_char)
    (by simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
        rintro q (rfl | rfl | rfl | rfl) <;> norm_num <;> reduce_mod_char <;> decide)

theorem w1 : IsWitness 1 1 :=
  ⟨by norm_num, by
    rw [show (1 : ℕ) ^ 2 + 1 = ([(2, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w2 : IsWitness 2 3 :=
  ⟨by norm_num, by
    rw [show (3 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w3 : IsWitness 3 7 :=
  ⟨by norm_num, by
    rw [show (7 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 2)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 2)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w4 : IsWitness 4 13 :=
  ⟨by norm_num, by
    rw [show (13 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 1), (17, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 1), (17, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w5 : IsWitness 5 182 :=
  ⟨by norm_num, by
    rw [show (182 : ℕ) ^ 2 + 1 = ([(5, 4), (53, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 4), (53, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w6 : IsWitness 6 43 :=
  ⟨by norm_num, by
    rw [show (43 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 2), (37, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 2), (37, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w7 : IsWitness 7 1068 :=
  ⟨by norm_num, by
    rw [show (1068 : ℕ) ^ 2 + 1 = ([(5, 6), (73, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 6), (73, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w8 : IsWitness 8 47 :=
  ⟨by norm_num, by
    rw [show (47 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 1), (13, 1), (17, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 1), (13, 1), (17, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w9 : IsWitness 9 268 :=
  ⟨by norm_num, by
    rw [show (268 : ℕ) ^ 2 + 1 = ([(5, 2), (13, 2), (17, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 2), (13, 2), (17, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w10 : IsWitness 10 443 :=
  ⟨by norm_num, by
    rw [show (443 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 4), (157, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 4), (157, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w11 : IsWitness 11 15905182 :=
  ⟨by norm_num, by
    rw [show (15905182 : ℕ) ^ 2 + 1 = ([(5, 10), (25904621, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 10), (25904621, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact p25904621 | norm_num) (by decide)]
    norm_num⟩

theorem w12 : IsWitness 12 157 :=
  ⟨by norm_num, by
    rw [show (157 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 2), (17, 1), (29, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 2), (17, 1), (29, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w13 : IsWitness 13 1832311432 :=
  ⟨by norm_num, by
    rw [show (1832311432 : ℕ) ^ 2 + 1 = ([(5, 12), (13751767793, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 12), (13751767793, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact p13751767793 | norm_num) (by decide)]
    norm_num⟩

theorem w14 : IsWitness 14 14557 :=
  ⟨by norm_num, by
    rw [show (14557 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 6), (6781, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 6), (6781, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w15 : IsWitness 15 16432 :=
  ⟨by norm_num, by
    rw [show (16432 : ℕ) ^ 2 + 1 = ([(5, 4), (41, 2), (257, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 4), (41, 2), (257, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w16 : IsWitness 16 307 :=
  ⟨by norm_num, by
    rw [show (307 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 3), (13, 1), (29, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 3), (13, 1), (29, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w17 : IsWitness 17 255250280182 :=
  ⟨by norm_num, by
    rw [show (255250280182 : ℕ) ^ 2 + 1 = ([(5, 16), (426984770981, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 16), (426984770981, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact p426984770981 | norm_num) (by decide)]
    norm_num⟩

theorem w18 : IsWitness 18 1407 :=
  ⟨by norm_num, by
    rw [show (1407 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 2), (17, 2), (137, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 2), (17, 2), (137, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w19 : IsWitness 19 355101282318 :=
  ⟨by norm_num, by
    rw [show (355101282318 : ℕ) ^ 2 + 1 = ([(5, 18), (33055551181, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 18), (33055551181, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact p33055551181 | norm_num) (by decide)]
    norm_num⟩

theorem w20 : IsWitness 20 3307 :=
  ⟨by norm_num, by
    rw [show (3307 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 4), (13, 1), (673, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 4), (13, 1), (673, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w21 : IsWitness 21 92682 :=
  ⟨by norm_num, by
    rw [show (92682 : ℕ) ^ 2 + 1 = ([(5, 6), (13, 2), (3253, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 6), (13, 2), (3253, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w22 : IsWitness 22 13391693 :=
  ⟨by norm_num, by
    rw [show (13391693 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 10), (9182077, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 10), (9182077, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w23 : IsWitness 23 21346690797155182 :=
  ⟨by norm_num, by
    rw [show (21346690797155182 : ℕ) ^ 2 + 1 = ([(5, 22), (191126551339456157, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 22), (191126551339456157, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact p191126551339456157 | norm_num) (by decide)]
    norm_num⟩

theorem w24 : IsWitness 24 993 :=
  ⟨by norm_num, by
    rw [show (993 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 2), (13, 1), (37, 1), (41, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 2), (13, 1), (37, 1), (41, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w25 : IsWitness 25 313932 :=
  ⟨by norm_num, by
    rw [show (313932 : ℕ) ^ 2 + 1 = ([(5, 4), (13, 4), (5521, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 4), (13, 4), (5521, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w26 : IsWitness 26 1341516693 :=
  ⟨by norm_num, by
    rw [show (1341516693 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 12), (3685718093, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 12), (3685718093, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> first | exact p3685718093 | norm_num) (by decide)]
    norm_num⟩

theorem w27 : IsWitness 27 51982 :=
  ⟨by norm_num, by
    rw [show (51982 : ℕ) ^ 2 + 1 = ([(5, 2), (13, 2), (17, 2), (2213, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 2), (13, 2), (17, 2), (2213, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w28 : IsWitness 28 16693 :=
  ⟨by norm_num, by
    rw [show (16693 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 6), (37, 1), (241, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 6), (37, 1), (241, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w29 : IsWitness 29 982692130687379186432 :=
  ⟨by norm_num, by
    rw [show (982692130687379186432 : ℕ) ^ 2 + 1 = ([(5, 28), (25922377757073309993713, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 28), (25922377757073309993713, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact p25922377757073309993713 | norm_num) (by decide)]
    norm_num⟩

theorem w30 : IsWitness 30 2943 :=
  ⟨by norm_num, by
    rw [show (2943 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 4), (13, 2), (41, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 4), (13, 2), (41, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem w31 : IsWitness 31 2444574943897581751068 :=
  ⟨by norm_num, by
    rw [show (2444574943897581751068 : ℕ) ^ 2 + 1 = ([(5, 30), (6416623862896477837609, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(5, 30), (6416623862896477837609, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> first | exact p6416623862896477837609 | norm_num) (by decide)]
    norm_num⟩

theorem w32 : IsWitness 32 2163 :=
  ⟨by norm_num, by
    rw [show (2163 : ℕ) ^ 2 + 1 = ([(2, 1), (5, 1), (13, 1), (17, 1), (29, 1), (73, 1)].map fun x : ℕ × ℕ => x.1 ^ x.2).prod by norm_num,
      card_div [(2, 1), (5, 1), (13, 1), (17, 1), (29, 1), (73, 1)] (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num) (by decide)]
    norm_num⟩

theorem h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 32 → ∃ k : ℕ, IsWitness n k := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, w1⟩
  · exact ⟨3, w2⟩
  · exact ⟨7, w3⟩
  · exact ⟨13, w4⟩
  · exact ⟨182, w5⟩
  · exact ⟨43, w6⟩
  · exact ⟨1068, w7⟩
  · exact ⟨47, w8⟩
  · exact ⟨268, w9⟩
  · exact ⟨443, w10⟩
  · exact ⟨15905182, w11⟩
  · exact ⟨157, w12⟩
  · exact ⟨1832311432, w13⟩
  · exact ⟨14557, w14⟩
  · exact ⟨16432, w15⟩
  · exact ⟨307, w16⟩
  · exact ⟨255250280182, w17⟩
  · exact ⟨1407, w18⟩
  · exact ⟨355101282318, w19⟩
  · exact ⟨3307, w20⟩
  · exact ⟨92682, w21⟩
  · exact ⟨13391693, w22⟩
  · exact ⟨21346690797155182, w23⟩
  · exact ⟨993, w24⟩
  · exact ⟨313932, w25⟩
  · exact ⟨1341516693, w26⟩
  · exact ⟨51982, w27⟩
  · exact ⟨16693, w28⟩
  · exact ⟨982692130687379186432, w29⟩
  · exact ⟨2943, w30⟩
  · exact ⟨2444574943897581751068, w31⟩
  · exact ⟨2163, w32⟩

end OMA.K1A353008

theorem OMA.solution : OMA.R_oeis_a353008_R1.H1 := OMA.K1A353008.h1
