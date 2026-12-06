import OMAReductions.R_oeis_a306513_R1
import Mathlib.Tactic

private lemma of_primes (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (hsum : p + q = 2 * n + 2) :
    ∃ q' r' : ℕ, 0 < q' ∧ 0 < r' ∧ Nat.Coprime q' r' ∧ Nat.totient q' + Nat.totient r' = 2 * n := by
  refine ⟨p, q, hp.pos, hq.pos, (Nat.coprime_primes hp hq).mpr (by omega), ?_⟩
  rw [Nat.totient_prime hp, Nat.totient_prime hq]
  have := hp.two_le; have := hq.two_le; omega

private lemma part1 (n : ℕ) (h1 : 3 ≤ n) (h2 : n ≤ 60) : ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact of_primes 3 3 5 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 4 3 7 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 5 5 7 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 6 3 11 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 7 3 13 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 8 5 13 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 9 3 17 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 10 3 19 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 11 5 19 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 12 3 23 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 13 5 23 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 14 7 23 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 15 3 29 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 16 3 31 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 17 5 31 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 18 7 31 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 19 3 37 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 20 5 37 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 21 3 41 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 22 3 43 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 23 5 43 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 24 3 47 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 25 5 47 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 26 7 47 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 27 3 53 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 28 5 53 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 29 7 53 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 30 3 59 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 31 3 61 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 32 5 61 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 33 7 61 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 34 3 67 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 35 5 67 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 36 3 71 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 37 3 73 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 38 5 73 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 39 7 73 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 40 3 79 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 41 5 79 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 42 3 83 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 43 5 83 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 44 7 83 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 45 3 89 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 46 5 89 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 47 7 89 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 48 19 79 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 49 3 97 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 50 5 97 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 51 3 101 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 52 3 103 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 53 5 103 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 54 3 107 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 55 3 109 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 56 5 109 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 57 3 113 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 58 5 113 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 59 7 113 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 60 13 109 (by norm_num) (by norm_num) (by omega) rfl

private lemma part2 (n : ℕ) (h1 : 61 ≤ n) (h2 : n ≤ 120) : ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact of_primes 61 11 113 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 62 13 113 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 63 19 109 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 64 3 127 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 65 5 127 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 66 3 131 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 67 5 131 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 68 7 131 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 69 3 137 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 70 3 139 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 71 5 139 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 72 7 139 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 73 11 137 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 74 11 139 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 75 3 149 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 76 3 151 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 77 5 151 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 78 7 151 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 79 3 157 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 80 5 157 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 81 7 157 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 82 3 163 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 83 5 163 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 84 3 167 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 85 5 167 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 86 7 167 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 87 3 173 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 88 5 173 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 89 7 173 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 90 3 179 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 91 3 181 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 92 5 181 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 93 7 181 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 94 11 179 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 95 11 181 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 96 3 191 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 97 3 193 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 98 5 193 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 99 3 197 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 100 3 199 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 101 5 199 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 102 7 199 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 103 11 197 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 104 11 199 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 105 13 199 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 106 3 211 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 107 5 211 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 108 7 211 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 109 23 197 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 110 11 211 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 111 13 211 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 112 3 223 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 113 5 223 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 114 3 227 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 115 3 229 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 116 5 229 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 117 3 233 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 118 5 233 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 119 7 233 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 120 3 239 (by norm_num) (by norm_num) (by omega) rfl

private lemma part3 (n : ℕ) (h1 : 121 ≤ n) (h2 : n ≤ 180) : ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact of_primes 121 3 241 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 122 5 241 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 123 7 241 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 124 11 239 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 125 11 241 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 126 3 251 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 127 5 251 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 128 7 251 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 129 3 257 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 130 5 257 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 131 7 257 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 132 3 263 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 133 5 263 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 134 7 263 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 135 3 269 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 136 3 271 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 137 5 271 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 138 7 271 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 139 3 277 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 140 5 277 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 141 3 281 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 142 3 283 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 143 5 283 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 144 7 283 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 145 11 281 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 146 11 283 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 147 3 293 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 148 5 293 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 149 7 293 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 150 19 283 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 151 11 293 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 152 13 293 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 153 31 277 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 154 3 307 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 155 5 307 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 156 3 311 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 157 3 313 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 158 5 313 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 159 3 317 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 160 5 317 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 161 7 317 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 162 13 313 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 163 11 317 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 164 13 317 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 165 19 313 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 166 3 331 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 167 5 331 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 168 7 331 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 169 3 337 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 170 5 337 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 171 7 337 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 172 29 317 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 173 11 337 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 174 3 347 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 175 3 349 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 176 5 349 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 177 3 353 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 178 5 353 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 179 7 353 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 180 3 359 (by norm_num) (by norm_num) (by omega) rfl

private lemma part4 (n : ℕ) (h1 : 181 ≤ n) (h2 : n ≤ 240) : ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact of_primes 181 5 359 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 182 7 359 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 183 19 349 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 184 3 367 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 185 5 367 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 186 7 367 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 187 3 373 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 188 5 373 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 189 7 373 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 190 3 379 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 191 5 379 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 192 3 383 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 193 5 383 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 194 7 383 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 195 3 389 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 196 5 389 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 197 7 389 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 198 19 379 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 199 3 397 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 200 5 397 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 201 3 401 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 202 5 401 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 203 7 401 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 204 13 397 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 205 3 409 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 206 5 409 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 207 7 409 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 208 17 401 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 209 11 409 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 210 3 419 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 211 3 421 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 212 5 421 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 213 7 421 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 214 11 419 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 215 11 421 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 216 3 431 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 217 3 433 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 218 5 433 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 219 7 433 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 220 3 439 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 221 5 439 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 222 3 443 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 223 5 443 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 224 7 443 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 225 3 449 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 226 5 449 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 227 7 449 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 228 19 439 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 229 3 457 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 230 5 457 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 231 3 461 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 232 3 463 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 233 5 463 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 234 3 467 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 235 5 467 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 236 7 467 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 237 13 463 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 238 11 467 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 239 13 467 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 240 3 479 (by norm_num) (by norm_num) (by omega) rfl

private lemma part5 (n : ℕ) (h1 : 241 ≤ n) (h2 : n ≤ 300) : ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  interval_cases n
  · exact of_primes 241 5 479 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 242 7 479 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 243 31 457 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 244 3 487 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 245 5 487 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 246 3 491 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 247 5 491 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 248 7 491 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 249 13 487 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 250 3 499 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 251 5 499 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 252 3 503 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 253 5 503 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 254 7 503 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 255 3 509 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 256 5 509 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 257 7 509 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 258 19 499 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 259 11 509 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 260 13 509 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 261 3 521 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 262 3 523 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 263 5 523 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 264 7 523 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 265 11 521 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 266 11 523 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 267 13 523 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 268 17 521 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 269 17 523 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 270 19 523 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 271 3 541 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 272 5 541 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 273 7 541 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 274 3 547 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 275 5 547 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 276 7 547 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 277 47 509 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 278 11 547 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 279 3 557 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 280 5 557 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 281 7 557 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 282 3 563 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 283 5 563 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 284 7 563 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 285 3 569 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 286 3 571 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 287 5 571 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 288 7 571 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 289 3 577 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 290 5 577 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 291 7 577 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 292 17 569 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 293 11 577 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 294 3 587 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 295 5 587 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 296 7 587 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 297 3 593 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 298 5 593 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 299 7 593 (by norm_num) (by norm_num) (by omega) rfl
  · exact of_primes 300 3 599 (by norm_num) (by norm_num) (by omega) rfl

theorem OMA.solution : OMA.R_oeis_a306513_R1.H1 := by
  intro n h1 h300
  if hn1 : n = 1 then subst hn1; exact ⟨1, 2, by omega, by omega, by decide, by decide⟩
  else if hn2 : n = 2 then subst hn2; exact ⟨3, 4, by omega, by omega, by decide, by decide⟩
  else if h1' : n ≤ 60 then exact part1 n (by omega) h1'
  else if h2' : n ≤ 120 then exact part2 n (by omega) h2'
  else if h3' : n ≤ 180 then exact part3 n (by omega) h3'
  else if h4' : n ≤ 240 then exact part4 n (by omega) h4'
  else exact part5 n (by omega) h300
