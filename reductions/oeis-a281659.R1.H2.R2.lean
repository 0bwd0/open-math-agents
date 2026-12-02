import OMAReductions.R_oeis_a281659_R1

/-!
# Squarefree descent for the odd part of A281659

Both quadratic forms are homogeneous. Representations therefore scale by
squares. The remaining cases are the squarefree kernels, together with the
two exceptional square classes whose primitive representatives are absent.
For those classes it suffices to treat odd prime square multipliers.
The seeds for every odd prime up to 211 are proved below, leaving only larger primes.
-/

namespace OMA.R_oeis_a281659_R1_H2_R2

open OMA.S_oeis_a281659

def H1 : Prop :=
  ∀ n : ℕ, Odd n → Squarefree n → n ≠ 71 → n ≠ 85 → ∃ x y z w : ℕ, P n x y z w

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 211 < p → ∃ x y z w : ℕ, P (71 * p ^ 2) x y z w

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → 211 < p → ∃ x y z w : ℕ, P (85 * p ^ 2) x y z w

lemma scale_representation (n k x y z w : ℕ) (h : P n x y z w) :
    P (k ^ 2 * n) (k * x) (k * y) (k * z) (k * w) := by
  rcases h with ⟨⟨r, hr⟩, hn⟩
  constructor
  · refine ⟨k * r, ?_⟩
    calc
      9 * (k * x) ^ 2 + 16 * (k * y) ^ 2 + 24 * (k * z) ^ 2 + 48 * (k * w) ^ 2 =
          k ^ 2 * (9 * x ^ 2 + 16 * y ^ 2 + 24 * z ^ 2 + 48 * w ^ 2) := by ring
      _ = k ^ 2 * (r * r) := by rw [hr]
      _ = (k * r) * (k * r) := by ring
  · calc
      (k * x) ^ 2 + (k * y) ^ 2 + (k * z) ^ 2 + (k * w) ^ 2 =
          k ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by ring
      _ = k ^ 2 * n := by rw [hn]

lemma lift_from_prime_square (b k : ℕ) (hk : Odd k) (hkl : 1 < k)
    (h : ∀ p : ℕ, p.Prime → Odd p → ∃ x y z w : ℕ, P (b * p ^ 2) x y z w) :
    ∃ x y z w : ℕ, P (b * k ^ 2) x y z w := by
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd (by omega : k ≠ 1)
  obtain ⟨q, hq⟩ := hpk
  have hpo : Odd p := (Nat.odd_mul.mp (show Odd (p * q) by simpa only [← hq] using hk)).1
  obtain ⟨x, y, z, w, hP⟩ := h p hp hpo
  refine ⟨q * x, q * y, q * z, q * w, ?_⟩
  have heq : q ^ 2 * (b * p ^ 2) = b * k ^ 2 := by rw [hq]; ring
  simpa only [heq] using scale_representation (b * p ^ 2) q x y z w hP

lemma seed_71_3 : P (71 * 3 ^ 2) 17 1 5 18 := by
  refine ⟨⟨137, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_5 : P (71 * 5 ^ 2) 27 31 2 9 := by
  refine ⟨⟨161, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_7 : P (71 * 7 ^ 2) 3 38 1 45 := by
  refine ⟨⟨347, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_11 : P (71 * 11 ^ 2) 75 22 9 49 := by
  refine ⟨⟨419, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_13 : P (71 * 13 ^ 2) 105 21 2 23 := by
  refine ⟨⟨363, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_17 : P (71 * 17 ^ 2) 15 39 2 137 := by
  refine ⟨⟨963, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_19 : P (71 * 19 ^ 2) 45 103 1 114 := by
  refine ⟨⟨901, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_23 : P (71 * 23 ^ 2) 45 153 5 110 := by
  refine ⟨⟨987, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_29 : P (71 * 29 ^ 2) 117 214 1 15 := by
  refine ⟨⟨931, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_31 : P (71 * 31 ^ 2) 21 246 7 85 := by
  refine ⟨⟨1149, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_37 : P (71 * 37 ^ 2) 267 122 1 105 := by
  refine ⟨⟨1187, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_41 : P (71 * 41 ^ 2) 103 209 6 255 := by
  refine ⟨⟨1979, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_43 : P (71 * 43 ^ 2) 345 43 1 102 := by
  refine ⟨⟨1265, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_47 : P (71 * 47 ^ 2) 33 150 5 365 := by
  refine ⟨⟨2601, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_53 : P (71 * 53 ^ 2) 291 293 3 170 := by
  refine ⟨⟨1877, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_59 : P (71 * 59 ^ 2) 15 381 2 319 := by
  refine ⟨⟨2685, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_61 : P (71 * 61 ^ 2) 465 187 1 114 := by
  refine ⟨⟨1769, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_67 : P (71 * 67 ^ 2) 399 142 15 373 := by
  refine ⟨⟨2905, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_71 : P (71 * 71 ^ 2) 597 9 14 35 := by
  refine ⟨⟨1809, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_73 : P (71 * 73 ^ 2) 563 190 3 159 := by
  refine ⟨⟨2155, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_79 : P (71 * 79 ^ 2) 495 438 1 79 := by
  refine ⟨⟨2361, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_83 : P (71 * 83 ^ 2) 465 514 7 93 := by
  refine ⟨⟨2567, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_89 : P (71 * 89 ^ 2) 501 558 5 1 := by
  refine ⟨⟨2691, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_97 : P (71 * 97 ^ 2) 381 562 3 455 := by
  refine ⟨⟨4037, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_101 : P (71 * 101 ^ 2) 335 782 9 21 := by
  refine ⟨⟨3289, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_103 : P (71 * 103 ^ 2) 303 802 1 135 := by
  refine ⟨⟨3463, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_107 : P (71 * 107 ^ 2) 27 710 5 555 := by
  refine ⟨⟨4781, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_109 : P (71 * 109 ^ 2) 555 701 5 210 := by
  refine ⟨⟨3571, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_113 : P (71 * 113 ^ 2) 97 905 18 279 := by
  refine ⟨⟨4115, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_127 : P (71 * 127 ^ 2) 147 1050 5 145 := by
  refine ⟨⟨4341, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_131 : P (71 * 131 ^ 2) 141 371 3 1030 := by
  refine ⟨⟨7301, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_137 : P (71 * 137 ^ 2) 1119 283 5 18 := by
  refine ⟨⟨3545, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_139 : P (71 * 139 ^ 2) 1125 258 1 199 := by
  refine ⟨⟨3789, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_149 : P (71 * 149 ^ 2) 399 994 3 655 := by
  refine ⟨⟨6151, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_151 : P (71 * 151 ^ 2) 351 1179 2 325 := by
  refine ⟨⟨5331, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_157 : P (71 * 157 ^ 2) 1197 537 1 170 := by
  refine ⟨⟨4347, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_163 : P (71 * 163 ^ 2) 513 598 1 1125 := by
  refine ⟨⟨8297, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_167 : P (71 * 167 ^ 2) 1161 13 2 795 := by
  refine ⟨⟨6517, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_173 : P (71 * 173 ^ 2) 117 1166 5 867 := by
  refine ⟨⟨7613, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_179 : P (71 * 179 ^ 2) 1387 94 9 585 := by
  refine ⟨⟨5821, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_181 : P (71 * 181 ^ 2) 1401 590 1 123 := by
  refine ⟨⟨4895, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_191 : P (71 * 191 ^ 2) 525 193 14 1509 := by
  refine ⟨⟨10601, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_193 : P (71 * 193 ^ 2) 1569 417 2 95 := by
  refine ⟨⟨5037, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_197 : P (71 * 197 ^ 2) 233 1355 15 930 := by
  refine ⟨⟨8449, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_199 : P (71 * 199 ^ 2) 1641 253 5 234 := by
  refine ⟨⟨5281, ?_⟩, ?_⟩ <;> norm_num

lemma seed_71_211 : P (71 * 211 ^ 2) 1125 694 3 1189 := by
  refine ⟨⟨9325, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_3 : P (85 * 3 ^ 2) 24 13 4 2 := by
  refine ⟨⟨92, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_5 : P (85 * 5 ^ 2) 40 5 4 22 := by
  refine ⟨⟨196, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_7 : P (85 * 7 ^ 2) 32 56 2 1 := by
  refine ⟨⟨244, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_11 : P (85 * 11 ^ 2) 43 80 10 44 := by
  refine ⟨⟨463, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_13 : P (85 * 13 ^ 2) 43 100 4 50 := by
  refine ⟨⟨545, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_17 : P (85 * 17 ^ 2) 128 76 2 49 := by
  refine ⟨⟨596, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_19 : P (85 * 19 ^ 2) 172 26 8 19 := by
  refine ⟨⟨544, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_23 : P (85 * 23 ^ 2) 36 190 0 87 := by
  refine ⟨⟨976, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_29 : P (85 * 29 ^ 2) 264 5 0 42 := by
  refine ⟨⟨844, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_31 : P (85 * 31 ^ 2) 67 274 2 46 := by
  refine ⟨⟨1159, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_37 : P (85 * 37 ^ 2) 5 320 4 118 := by
  refine ⟨⟨1519, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_41 : P (85 * 41 ^ 2) 121 8 4 358 := by
  refine ⟨⟨2507, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_43 : P (85 * 43 ^ 2) 335 50 2 206 := by
  refine ⟨⟨1757, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_47 : P (85 * 47 ^ 2) 348 95 6 240 := by
  refine ⟨⟨2000, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_53 : P (85 * 53 ^ 2) 337 346 2 74 := by
  refine ⟨⟨1789, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_59 : P (85 * 59 ^ 2) 272 416 2 221 := by
  refine ⟨⟨2404, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_61 : P (85 * 61 ^ 2) 360 355 12 246 := by
  refine ⟨⟨2468, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_67 : P (85 * 67 ^ 2) 232 515 4 250 := by
  refine ⟨⟨2780, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_71 : P (85 * 71 ^ 2) 220 455 2 416 := by
  refine ⟨⟨3472, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_73 : P (85 * 73 ^ 2) 529 412 4 58 := by
  refine ⟨⟨2323, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_79 : P (85 * 79 ^ 2) 316 655 2 40 := by
  refine ⟨⟨2800, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_83 : P (85 * 83 ^ 2) 661 212 4 322 := by
  refine ⟨⟨3103, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_89 : P (85 * 89 ^ 2) 17 614 8 544 := by
  refine ⟨⟨4499, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_97 : P (85 * 97 ^ 2) 727 460 10 244 := by
  refine ⟨⟨3317, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_101 : P (85 * 101 ^ 2) 245 380 8 814 := by
  refine ⟨⟨5887, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_103 : P (85 * 103 ^ 2) 472 575 16 590 := by
  refine ⟨⟨4900, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_107 : P (85 * 107 ^ 2) 637 740 14 140 := by
  refine ⟨⟨3655, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_109 : P (85 * 109 ^ 2) 80 1000 2 59 := by
  refine ⟨⟨4028, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_113 : P (85 * 113 ^ 2) 944 432 6 87 := by
  refine ⟨⟨3372, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_127 : P (85 * 127 ^ 2) 143 1160 4 70 := by
  refine ⟨⟨4685, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_131 : P (85 * 131 ^ 2) 340 1115 2 316 := by
  refine ⟨⟨5072, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_137 : P (85 * 137 ^ 2) 1148 90 0 519 := by
  refine ⟨⟨4992, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_139 : P (85 * 139 ^ 2) 1192 461 8 94 := by
  refine ⟨⟨4076, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_149 : P (85 * 149 ^ 2) 1216 620 2 155 := by
  refine ⟨⟨4540, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_151 : P (85 * 151 ^ 2) 1121 812 14 148 := by
  refine ⟨⟨4787, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_157 : P (85 * 157 ^ 2) 1228 251 2 724 := by
  refine ⟨⟨6304, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_163 : P (85 * 163 ^ 2) 352 1376 2 491 := by
  refine ⟨⟨6556, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_167 : P (85 * 167 ^ 2) 1031 1072 4 398 := by
  refine ⟨⟨5963, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_173 : P (85 * 173 ^ 2) 1108 845 10 776 := by
  refine ⟨⟨7168, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_179 : P (85 * 179 ^ 2) 1388 450 0 771 := by
  refine ⟨⟨7008, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_181 : P (85 * 181 ^ 2) 187 450 0 1596 := by
  refine ⟨⟨11217, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_191 : P (85 * 191 ^ 2) 947 934 2 1154 := by
  refine ⟨⟨9271, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_193 : P (85 * 193 ^ 2) 1668 530 0 321 := by
  refine ⟨⟨5872, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_197 : P (85 * 197 ^ 2) 1608 835 0 126 := by
  refine ⟨⟨5932, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_199 : P (85 * 199 ^ 2) 1604 535 10 712 := by
  refine ⟨⟨7216, ?_⟩, ?_⟩ <;> norm_num

lemma seed_85_211 : P (85 * 211 ^ 2) 1492 866 8 899 := by
  refine ⟨⟨8416, ?_⟩, ?_⟩ <;> norm_num

lemma small_odd_prime_cases (p : ℕ) (hp : p.Prime) (ho : Odd p) (hbound : p ≤ 211) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 ∨ p = 53 ∨ p = 59 ∨ p = 61 ∨ p = 67 ∨ p = 71 ∨ p = 73 ∨ p = 79 ∨ p = 83 ∨ p = 89 ∨ p = 97 ∨ p = 101 ∨ p = 103 ∨ p = 107 ∨ p = 109 ∨ p = 113 ∨ p = 127 ∨ p = 131 ∨ p = 137 ∨ p = 139 ∨ p = 149 ∨ p = 151 ∨ p = 157 ∨ p = 163 ∨ p = 167 ∨ p = 173 ∨ p = 179 ∨ p = 181 ∨ p = 191 ∨ p = 193 ∨ p = 197 ∨ p = 199 ∨ p = 211 := by
  have hp2 := hp.two_le
  interval_cases p <;> norm_num at *

lemma small_prime_seeds_71 (p : ℕ) (hp : p.Prime) (ho : Odd p) (hbound : p ≤ 211) :
    ∃ x y z w : ℕ, P (71 * p ^ 2) x y z w := by
  rcases small_odd_prime_cases p hp ho hbound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨17, 1, 5, 18, seed_71_3⟩
  · exact ⟨27, 31, 2, 9, seed_71_5⟩
  · exact ⟨3, 38, 1, 45, seed_71_7⟩
  · exact ⟨75, 22, 9, 49, seed_71_11⟩
  · exact ⟨105, 21, 2, 23, seed_71_13⟩
  · exact ⟨15, 39, 2, 137, seed_71_17⟩
  · exact ⟨45, 103, 1, 114, seed_71_19⟩
  · exact ⟨45, 153, 5, 110, seed_71_23⟩
  · exact ⟨117, 214, 1, 15, seed_71_29⟩
  · exact ⟨21, 246, 7, 85, seed_71_31⟩
  · exact ⟨267, 122, 1, 105, seed_71_37⟩
  · exact ⟨103, 209, 6, 255, seed_71_41⟩
  · exact ⟨345, 43, 1, 102, seed_71_43⟩
  · exact ⟨33, 150, 5, 365, seed_71_47⟩
  · exact ⟨291, 293, 3, 170, seed_71_53⟩
  · exact ⟨15, 381, 2, 319, seed_71_59⟩
  · exact ⟨465, 187, 1, 114, seed_71_61⟩
  · exact ⟨399, 142, 15, 373, seed_71_67⟩
  · exact ⟨597, 9, 14, 35, seed_71_71⟩
  · exact ⟨563, 190, 3, 159, seed_71_73⟩
  · exact ⟨495, 438, 1, 79, seed_71_79⟩
  · exact ⟨465, 514, 7, 93, seed_71_83⟩
  · exact ⟨501, 558, 5, 1, seed_71_89⟩
  · exact ⟨381, 562, 3, 455, seed_71_97⟩
  · exact ⟨335, 782, 9, 21, seed_71_101⟩
  · exact ⟨303, 802, 1, 135, seed_71_103⟩
  · exact ⟨27, 710, 5, 555, seed_71_107⟩
  · exact ⟨555, 701, 5, 210, seed_71_109⟩
  · exact ⟨97, 905, 18, 279, seed_71_113⟩
  · exact ⟨147, 1050, 5, 145, seed_71_127⟩
  · exact ⟨141, 371, 3, 1030, seed_71_131⟩
  · exact ⟨1119, 283, 5, 18, seed_71_137⟩
  · exact ⟨1125, 258, 1, 199, seed_71_139⟩
  · exact ⟨399, 994, 3, 655, seed_71_149⟩
  · exact ⟨351, 1179, 2, 325, seed_71_151⟩
  · exact ⟨1197, 537, 1, 170, seed_71_157⟩
  · exact ⟨513, 598, 1, 1125, seed_71_163⟩
  · exact ⟨1161, 13, 2, 795, seed_71_167⟩
  · exact ⟨117, 1166, 5, 867, seed_71_173⟩
  · exact ⟨1387, 94, 9, 585, seed_71_179⟩
  · exact ⟨1401, 590, 1, 123, seed_71_181⟩
  · exact ⟨525, 193, 14, 1509, seed_71_191⟩
  · exact ⟨1569, 417, 2, 95, seed_71_193⟩
  · exact ⟨233, 1355, 15, 930, seed_71_197⟩
  · exact ⟨1641, 253, 5, 234, seed_71_199⟩
  · exact ⟨1125, 694, 3, 1189, seed_71_211⟩

lemma small_prime_seeds_85 (p : ℕ) (hp : p.Prime) (ho : Odd p) (hbound : p ≤ 211) :
    ∃ x y z w : ℕ, P (85 * p ^ 2) x y z w := by
  rcases small_odd_prime_cases p hp ho hbound with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨24, 13, 4, 2, seed_85_3⟩
  · exact ⟨40, 5, 4, 22, seed_85_5⟩
  · exact ⟨32, 56, 2, 1, seed_85_7⟩
  · exact ⟨43, 80, 10, 44, seed_85_11⟩
  · exact ⟨43, 100, 4, 50, seed_85_13⟩
  · exact ⟨128, 76, 2, 49, seed_85_17⟩
  · exact ⟨172, 26, 8, 19, seed_85_19⟩
  · exact ⟨36, 190, 0, 87, seed_85_23⟩
  · exact ⟨264, 5, 0, 42, seed_85_29⟩
  · exact ⟨67, 274, 2, 46, seed_85_31⟩
  · exact ⟨5, 320, 4, 118, seed_85_37⟩
  · exact ⟨121, 8, 4, 358, seed_85_41⟩
  · exact ⟨335, 50, 2, 206, seed_85_43⟩
  · exact ⟨348, 95, 6, 240, seed_85_47⟩
  · exact ⟨337, 346, 2, 74, seed_85_53⟩
  · exact ⟨272, 416, 2, 221, seed_85_59⟩
  · exact ⟨360, 355, 12, 246, seed_85_61⟩
  · exact ⟨232, 515, 4, 250, seed_85_67⟩
  · exact ⟨220, 455, 2, 416, seed_85_71⟩
  · exact ⟨529, 412, 4, 58, seed_85_73⟩
  · exact ⟨316, 655, 2, 40, seed_85_79⟩
  · exact ⟨661, 212, 4, 322, seed_85_83⟩
  · exact ⟨17, 614, 8, 544, seed_85_89⟩
  · exact ⟨727, 460, 10, 244, seed_85_97⟩
  · exact ⟨245, 380, 8, 814, seed_85_101⟩
  · exact ⟨472, 575, 16, 590, seed_85_103⟩
  · exact ⟨637, 740, 14, 140, seed_85_107⟩
  · exact ⟨80, 1000, 2, 59, seed_85_109⟩
  · exact ⟨944, 432, 6, 87, seed_85_113⟩
  · exact ⟨143, 1160, 4, 70, seed_85_127⟩
  · exact ⟨340, 1115, 2, 316, seed_85_131⟩
  · exact ⟨1148, 90, 0, 519, seed_85_137⟩
  · exact ⟨1192, 461, 8, 94, seed_85_139⟩
  · exact ⟨1216, 620, 2, 155, seed_85_149⟩
  · exact ⟨1121, 812, 14, 148, seed_85_151⟩
  · exact ⟨1228, 251, 2, 724, seed_85_157⟩
  · exact ⟨352, 1376, 2, 491, seed_85_163⟩
  · exact ⟨1031, 1072, 4, 398, seed_85_167⟩
  · exact ⟨1108, 845, 10, 776, seed_85_173⟩
  · exact ⟨1388, 450, 0, 771, seed_85_179⟩
  · exact ⟨187, 450, 0, 1596, seed_85_181⟩
  · exact ⟨947, 934, 2, 1154, seed_85_191⟩
  · exact ⟨1668, 530, 0, 321, seed_85_193⟩
  · exact ⟨1608, 835, 0, 126, seed_85_197⟩
  · exact ⟨1604, 535, 10, 712, seed_85_199⟩
  · exact ⟨1492, 866, 8, 899, seed_85_211⟩

/- An explicit family also supplies infinitely many odd nonsquare inputs. -/
lemma quartic_representation (t : ℕ) :
    P (16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1)
      (4 * t ^ 2 + 8 * t + 3) (3 * t + 3) 0 0 := by
  refine ⟨⟨3 * (4 * (t + 1) ^ 2 + 1), ?_⟩, ?_⟩ <;> ring

lemma quartic_nonsquare (t : ℕ) :
    ¬ IsSquare (16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1) := by
  rintro ⟨r, hr⟩
  have hlo : (4 * (t + 1) ^ 2) ^ 2 < 16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1 := by
    nlinarith [sq_nonneg (t : ℤ)]
  have hhi : 16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1 < (4 * (t + 1) ^ 2 + 1) ^ 2 := by
    calc
      _ < (16 * (t + 1) ^ 4 + (t + 1) ^ 2 + 1) + 7 * (t + 1) ^ 2 := by
        have hpos : 0 < 7 * (t + 1) ^ 2 := by positivity
        omega
      _ = _ := by ring
  have hcases : r ≤ 4 * (t + 1) ^ 2 ∨ 4 * (t + 1) ^ 2 + 1 ≤ r := by omega
  rcases hcases with h | h <;> nlinarith

lemma quartic_odd (u : ℕ) : Odd (16 * ((2 * u + 1) + 1) ^ 4 + ((2 * u + 1) + 1) ^ 2 + 1) := by
  refine ⟨8 * (2 * u + 2) ^ 4 + 2 * (u + 1) ^ 2, ?_⟩
  ring

theorem infinitely_many_odd_nonsquare :
    Set.Infinite {n : ℕ | Odd n ∧ ¬ IsSquare n ∧ 0 < a n} := by
  let f : ℕ → ℕ := fun u => 16 * ((2 * u + 1) + 1) ^ 4 + ((2 * u + 1) + 1) ^ 2 + 1
  have hm : StrictMono f := by
    intro u v huv
    dsimp [f]
    gcongr
  have hi : Set.Infinite (Set.range f) := Set.infinite_range_of_injective hm.injective
  apply hi.mono
  rintro n ⟨u, rfl⟩
  refine ⟨quartic_odd u, quartic_nonsquare (2 * u + 1), ?_⟩
  apply (OMA.R_oeis_a281659_R1.pos_iff _).mpr
  exact ⟨_, _, 0, 0, quartic_representation (2 * u + 1)⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a281659_R1.H2 := by
  intro hfree h71 h85 n hn _ hn71 hn85
  have all71 : ∀ p : ℕ, p.Prime → Odd p → ∃ x y z w : ℕ, P (71 * p ^ 2) x y z w := by
    intro p hp ho
    by_cases hsmall : p ≤ 211
    · exact small_prime_seeds_71 p hp ho hsmall
    · exact h71 p hp ho (by omega)
  have all85 : ∀ p : ℕ, p.Prime → Odd p → ∃ x y z w : ℕ, P (85 * p ^ 2) x y z w := by
    intro p hp ho
    by_cases hsmall : p ≤ 211
    · exact small_prime_seeds_85 p hp ho hsmall
    · exact h85 p hp ho (by omega)
  obtain ⟨a, k, hka, hfreea⟩ := Nat.sq_mul_squarefree n
  have hodd : Odd (k ^ 2 * a) := by simpa only [hka] using hn
  have ha : Odd a := (Nat.odd_mul.mp hodd).2
  have hk : Odd k := by
    simpa [pow_two, Nat.odd_mul] using (Nat.odd_mul.mp hodd).1
  by_cases ha71 : a = 71
  · subst a
    have hk1 : k ≠ 1 := by
      intro h
      apply hn71
      simpa [h] using hka.symm
    have hkl : 1 < k := by
      obtain ⟨t, ht⟩ := hk
      omega
    rw [← hka]
    simpa only [Nat.mul_comm] using lift_from_prime_square 71 k hk hkl all71
  · by_cases ha85 : a = 85
    · subst a
      have hk1 : k ≠ 1 := by
        intro h
        apply hn85
        simpa [h] using hka.symm
      have hkl : 1 < k := by
        obtain ⟨t, ht⟩ := hk
        omega
      rw [← hka]
      simpa only [Nat.mul_comm] using lift_from_prime_square 85 k hk hkl all85
    · obtain ⟨x, y, z, w, hP⟩ := hfree a ha hfreea ha71 ha85
      refine ⟨k * x, k * y, k * z, k * w, ?_⟩
      simpa only [hka] using scale_representation a k x y z w hP

end OMA.R_oeis_a281659_R1_H2_R2
