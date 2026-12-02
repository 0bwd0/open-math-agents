import OMAReductions.R_oeis_a204065_R1


namespace OMA.Tables_oeis_a204065_R1_H1

private def verifies (test : ℕ → ℕ → Bool) (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => test n x && verifies test (n+1) xs

private theorem extractWitness (test : ℕ → ℕ → Bool) (n : ℕ) (xs : List ℕ)
    (hc : verifies test n xs = true) (m : ℕ) (hlo : n ≤ m) (hhi : m < n + xs.length) :
    ∃ x, test m x = true := by
  induction xs generalizing n with
  | nil => simp at hhi; omega
  | cons x xs ih =>
    have hc' : test n x = true ∧ verifies test (n+1) xs = true := Bool.and_eq_true_iff.mp hc
    by_cases e : m = n
    · exact ⟨x, by simpa [e] using hc'.1⟩
    · simp only [List.length_cons] at hhi
      exact ih (n+1) hc'.2 (by omega) (by omega)

-- The bounded primality test adapts the generic divisor checker in the merged Oppermann R1.H1 proof.
/-- Trial division of `n` by `d, d + 1, ...`, for at most `fuel` divisors, succeeding once
`d * d > n`. Running out of fuel counts as failure. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else (n % d != 0) && noDiv n fuel (d + 1)

theorem noDiv_spec (n : ℕ) : ∀ fuel d : ℕ, noDiv n fuel d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [noDiv] at h
  | succ fuel ih =>
    intro d h m hdm hmn hdiv
    unfold noDiv at h
    by_cases hlt : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 m hlt' hmn hdiv

/-- The product of the primes up to `300`. -/
def P300 : ℕ := 2043779758005154482257388030892804056228591188672553240869361360495290305558100337270153956915591354354320728837959427210

set_option maxRecDepth 12000 in
theorem small_hit : ∀ m : ℕ, m ≤ 300 → 2 ≤ m → Nat.gcd m P300 ≠ 1 := by decide +kernel

/-- A Boolean primality test for `n < 301 ^ 2`: trial division up to `300`, and above it
coprimality with the primes up to `300`. -/
def isPrimeB (n : ℕ) : Bool :=
  if n ≤ 300 then decide (2 ≤ n) && noDiv n n 2
  else decide (n < 90601) && Nat.gcd n P300 == 1

theorem isPrimeB_spec {n : ℕ} (h : isPrimeB n = true) : Nat.Prime n := by
  unfold isPrimeB at h
  split_ifs at h with hn
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h2, hd⟩ := h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hne : n ≠ 1 := by omega
    have hmin := (Nat.minFac_prime hne).two_le
    exact noDiv_spec n n 2 hd (Nat.minFac n) hmin (by nlinarith) (Nat.minFac_dvd n)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨h2, hg⟩ := h
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega) hnp
    have hne : n ≠ 1 := by omega
    have hmin := (Nat.minFac_prime hne).two_le
    have hle : Nat.minFac n ≤ 300 := by nlinarith
    apply small_hit (Nat.minFac n) hle hmin
    exact Nat.eq_one_of_dvd_one (hg ▸ Nat.gcd_dvd_gcd_of_dvd_left P300 (Nat.minFac_dvd n))

private def bits (n : ℕ) := (n^16).log2
private def test (n k : ℕ) : Bool := decide (
  n ∈ ([1,21,326,341,626] : List ℕ) ∨
  (1600*k)^2 < n * (69 * bits n)^2 ∧ isPrimeB (n+k) = true ∧ isPrimeB (n+k^2) = true)

private theorem bound_witness (n k : ℕ) (hn : 0 < n)
    (h : (1600*k)^2 < n * (69 * bits n)^2) :
    (k : ℝ) < Real.sqrt n * Real.log n := by
  let d := bits n
  have hpowNat : 2^d ≤ n^16 := Nat.log2_self_le (by positivity)
  have hpow : (2:ℝ)^d ≤ (n:ℝ)^16 := by exact_mod_cast hpowNat
  have hlog := Real.log_le_log (show (0:ℝ) < 2^d by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have htwo : (69:ℝ) / 100 ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hscaled := mul_le_mul_of_nonneg_left htwo (show 0 ≤ (d:ℝ) by positivity)
  have hr : (d:ℝ) * (69/100) ≤ 16 * Real.log (n:ℝ) := by
    exact hscaled.trans (by simpa only [Nat.cast_ofNat] using hlog)
  have hl : 69*(d:ℝ) ≤ 1600*Real.log n := by
    calc
      _ = 100*((d:ℝ)*(69/100)) := by ring
      _ ≤ 100*(16*Real.log (n:ℝ)) := mul_le_mul_of_nonneg_left hr (by norm_num)
      _ = _ := by ring
  have hk : (1600*(k:ℝ))^2 < (n:ℝ)*(69*(d:ℝ))^2 := by exact_mod_cast h
  have hsq : (1600*(k:ℝ))^2 < (Real.sqrt n * (69*(d:ℝ)))^2 := by
    rw [mul_pow (Real.sqrt (n:ℝ)) (69*(d:ℝ)), Real.sq_sqrt (by positivity)]
    exact hk
  have hlin := (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  have hmul := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg n)
  linarith only [hlin,hmul]


private def data_1 : List ℕ := [0, 0, 0, 1, 0, 1, 0, 3, 2, 1, 0, 1, 0, 3, 2, 1, 0, 1, 0, 3, 0, 1, 0, 7, 4, 15, 2, 1, 0, 1, 0, 9, 8, 3, 6, 1, 0, 3, 2, 1, 0, 1, 0, 3, 8, 1, 0, 5]
set_option maxRecDepth 12000 in
private theorem block_1 (m : ℕ) (lo : 1 ≤ m) (hi : m < 49) : ∃ x, test m x = true := by
  exact extractWitness test 1 data_1 (by decide +kernel) m lo (by simpa [data_1] using hi)

private def data_49 : List ℕ := [10, 3, 10, 1, 0, 5, 4, 15, 2, 1, 0, 1, 0, 21, 4, 3, 6, 1, 0, 15, 2, 1, 0, 1, 0, 33, 8, 25, 6, 1, 0, 3, 16, 1, 0, 5, 4, 15, 14, 1, 0, 7, 6, 9, 4, 3, 6, 1]
set_option maxRecDepth 12000 in
private theorem block_49 (m : ℕ) (lo : 49 ≤ m) (hi : m < 97) : ∃ x, test m x = true := by
  exact extractWitness test 49 data_49 (by decide +kernel) m lo (by simpa [data_49] using hi)

private def data_97 : List ℕ := [0, 3, 2, 1, 0, 1, 0, 3, 2, 1, 0, 1, 0, 27, 16, 1, 0, 13, 22, 21, 14, 9, 12, 11, 6, 15, 4, 7, 12, 1, 0, 3, 8, 1, 0, 5, 4, 15, 2, 1, 0, 1, 0, 33, 10, 7, 6, 7]
set_option maxRecDepth 12000 in
private theorem block_97 (m : ℕ) (lo : 97 ≤ m) (hi : m < 145) : ∃ x, test m x = true := by
  exact extractWitness test 97 data_97 (by decide +kernel) m lo (by simpa [data_97] using hi)

private def data_145 : List ℕ := [6, 21, 2, 1, 0, 1, 0, 21, 14, 3, 18, 1, 0, 9, 8, 19, 6, 1, 0, 3, 8, 1, 0, 5, 10, 3, 10, 1, 0, 5, 4, 15, 2, 1, 0, 1, 0, 9, 10, 7, 42, 5, 6, 3, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_145 (m : ℕ) (lo : 145 ≤ m) (hi : m < 193) : ∃ x, test m x = true := by
  exact extractWitness test 145 data_145 (by decide +kernel) m lo (by simpa [data_145] using hi)

private def data_193 : List ℕ := [0, 33, 2, 1, 0, 1, 0, 27, 26, 9, 30, 23, 6, 21, 4, 15, 30, 1, 0, 21, 10, 13, 12, 11, 10, 15, 8, 3, 6, 1, 0, 3, 2, 1, 0, 1, 0, 3, 10, 1, 0, 7, 4, 15, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_193 (m : ℕ) (lo : 193 ≤ m) (hi : m < 241) : ∃ x, test m x = true := by
  exact extractWitness test 193 data_193 (by decide +kernel) m lo (by simpa [data_193] using hi)

private def data_241 : List ℕ := [0, 15, 8, 7, 6, 5, 4, 3, 8, 1, 0, 5, 4, 3, 22, 1, 0, 5, 10, 3, 20, 1, 0, 7, 4, 15, 2, 1, 0, 1, 0, 9, 8, 3, 6, 1, 0, 15, 2, 1, 0, 1, 0, 27, 8, 21, 24, 5]
set_option maxRecDepth 12000 in
private theorem block_241 (m : ℕ) (lo : 241 ≤ m) (hi : m < 289) : ∃ x, test m x = true := by
  exact extractWitness test 241 data_241 (by decide +kernel) m lo (by simpa [data_241] using hi)

private def data_289 : List ℕ := [18, 27, 16, 1, 0, 13, 12, 15, 10, 9, 12, 7, 6, 9, 8, 3, 12, 1, 0, 3, 2, 1, 0, 1, 0, 45, 16, 1, 0, 13, 12, 27, 10, 15, 30, 7, 22, 0, 20, 3, 18, 1, 0, 15, 4, 13, 12, 1]
set_option maxRecDepth 12000 in
private theorem block_289 (m : ℕ) (lo : 289 ≤ m) (hi : m < 337) : ∃ x, test m x = true := by
  exact extractWitness test 289 data_289 (by decide +kernel) m lo (by simpa [data_289] using hi)

private def data_337 : List ℕ := [0, 9, 10, 7, 0, 5, 4, 3, 2, 1, 0, 1, 0, 3, 16, 1, 0, 5, 12, 45, 10, 1, 0, 7, 6, 27, 4, 3, 24, 1, 0, 15, 20, 3, 96, 1, 0, 15, 8, 111, 12, 1, 0, 3, 80, 1, 0, 5]
set_option maxRecDepth 12000 in
private theorem block_337 (m : ℕ) (lo : 337 ≤ m) (hi : m < 385) : ∃ x, test m x = true := by
  exact extractWitness test 337 data_337 (by decide +kernel) m lo (by simpa [data_337] using hi)

private def data_385 : List ℕ := [4, 45, 10, 1, 0, 7, 10, 39, 4, 7, 6, 1, 0, 21, 10, 1, 0, 17, 6, 63, 4, 15, 24, 1, 0, 9, 20, 7, 6, 5, 4, 15, 2, 1, 0, 1, 0, 9, 8, 25, 6, 65, 4, 15, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_385 (m : ℕ) (lo : 385 ≤ m) (hi : m < 433) : ∃ x, test m x = true := by
  exact extractWitness test 385 data_385 (by decide +kernel) m lo (by simpa [data_385] using hi)

private def data_433 : List ℕ := [0, 15, 8, 21, 24, 1, 0, 3, 26, 1, 0, 13, 4, 21, 10, 1, 0, 7, 6, 15, 26, 3, 6, 1, 0, 3, 2, 1, 0, 1, 0, 27, 14, 1, 0, 19, 10, 21, 16, 7, 6, 5, 4, 15, 10, 1, 0, 11]
set_option maxRecDepth 12000 in
private theorem block_433 (m : ℕ) (lo : 433 ≤ m) (hi : m < 481) : ∃ x, test m x = true := by
  exact extractWitness test 433 data_433 (by decide +kernel) m lo (by simpa [data_433] using hi)

private def data_481 : List ℕ := [40, 9, 4, 15, 6, 1, 0, 21, 58, 1, 0, 7, 10, 15, 14, 45, 12, 1, 0, 3, 46, 1, 0, 37, 4, 135, 34, 1, 0, 11, 60, 9, 8, 7, 48, 5, 24, 39, 2, 1, 0, 1, 0, 33, 22, 15, 30, 35]
set_option maxRecDepth 12000 in
private theorem block_481 (m : ℕ) (lo : 481 ≤ m) (hi : m < 529) : ∃ x, test m x = true := by
  exact extractWitness test 481 data_481 (by decide +kernel) m lo (by simpa [data_481] using hi)

private def data_529 : List ℕ := [12, 27, 10, 9, 24, 23, 6, 21, 20, 3, 18, 1, 0, 21, 14, 43, 42, 1, 0, 15, 8, 7, 6, 5, 4, 3, 8, 1, 0, 13, 10, 3, 10, 1, 0, 7, 6, 51, 2, 1, 0, 1, 0, 15, 14, 13, 12, 1]
set_option maxRecDepth 12000 in
private theorem block_529 (m : ℕ) (lo : 529 ≤ m) (hi : m < 577) : ∃ x, test m x = true := by
  exact extractWitness test 529 data_529 (by decide +kernel) m lo (by simpa [data_529] using hi)

private def data_577 : List ℕ := [0, 9, 8, 19, 6, 5, 4, 3, 22, 1, 0, 5, 12, 3, 10, 1, 0, 5, 6, 45, 2, 1, 0, 1, 0, 15, 4, 3, 36, 1, 0, 33, 8, 3, 6, 1, 0, 63, 2, 1, 0, 1, 0, 21, 20, 19, 18, 7]
set_option maxRecDepth 12000 in
private theorem block_577 (m : ℕ) (lo : 577 ≤ m) (hi : m < 625) : ∃ x, test m x = true := by
  exact extractWitness test 577 data_577 (by decide +kernel) m lo (by simpa [data_577] using hi)

private def data_625 : List ℕ := [6, 0, 4, 13, 12, 1, 0, 15, 10, 7, 42, 5, 4, 3, 2, 1, 0, 1, 0, 3, 8, 1, 0, 5, 28, 3, 10, 1, 0, 85, 6, 21, 2, 1, 0, 1, 0, 15, 14, 45, 12, 11, 34, 141, 8, 7, 30, 1]
set_option maxRecDepth 12000 in
private theorem block_625 (m : ℕ) (lo : 625 ≤ m) (hi : m < 673) : ∃ x, test m x = true := by
  exact extractWitness test 625 data_625 (by decide +kernel) m lo (by simpa [data_625] using hi)

private def data_673 : List ℕ := [0, 3, 8, 1, 0, 49, 12, 63, 46, 1, 0, 7, 16, 15, 14, 13, 150, 1, 0, 9, 8, 7, 48, 31, 22, 75, 28, 1, 0, 7, 6, 15, 28, 45, 36, 1, 0, 63, 16, 7, 30, 5, 12, 45, 22, 1, 0, 7]
set_option maxRecDepth 12000 in
private theorem block_673 (m : ℕ) (lo : 673 ≤ m) (hi : m < 721) : ∃ x, test m x = true := by
  exact extractWitness test 673 data_673 (by decide +kernel) m lo (by simpa [data_673] using hi)

private def data_721 : List ℕ := [6, 21, 4, 3, 18, 1, 0, 15, 10, 3, 66, 1, 0, 63, 4, 25, 6, 1, 0, 21, 16, 1, 0, 17, 24, 15, 22, 3, 60, 1, 0, 21, 4, 55, 54, 1, 0, 15, 10, 1, 0, 7, 10, 45, 8, 45, 30, 1]
set_option maxRecDepth 12000 in
private theorem block_721 (m : ℕ) (lo : 721 ≤ m) (hi : m < 769) : ∃ x, test m x = true := by
  exact extractWitness test 721 data_721 (by decide +kernel) m lo (by simpa [data_721] using hi)

private def data_769 : List ℕ := [0, 27, 26, 1, 0, 23, 12, 21, 10, 9, 18, 7, 40, 27, 26, 13, 12, 1, 0, 21, 8, 7, 6, 19, 4, 15, 14, 1, 0, 11, 22, 9, 20, 9, 6, 5, 4, 15, 2, 1, 0, 1, 0, 45, 8, 7, 42, 11]
set_option maxRecDepth 12000 in
private theorem block_769 (m : ℕ) (lo : 769 ≤ m) (hi : m < 817) : ∃ x, test m x = true := by
  exact extractWitness test 769 data_769 (by decide +kernel) m lo (by simpa [data_769] using hi)

private def data_817 : List ℕ := [6, 3, 2, 1, 0, 1, 0, 15, 2, 1, 0, 1, 0, 9, 50, 7, 24, 5, 22, 21, 16, 1, 0, 13, 16, 21, 14, 13, 36, 11, 6, 9, 32, 3, 6, 1, 0, 3, 2, 1, 0, 1, 0, 21, 16, 1, 0, 13]
set_option maxRecDepth 12000 in
private theorem block_817 (m : ℕ) (lo : 817 ≤ m) (hi : m < 865) : ∃ x, test m x = true := by
  exact extractWitness test 817 data_817 (by decide +kernel) m lo (by simpa [data_817] using hi)

private def data_865 : List ℕ := [12, 15, 10, 15, 12, 7, 6, 9, 8, 3, 6, 1, 0, 3, 2, 1, 0, 1, 0, 27, 56, 1, 0, 19, 18, 39, 20, 15, 18, 13, 12, 75, 10, 49, 42, 11, 6, 9, 4, 7, 6, 1, 0, 33, 10, 1, 0, 17]
set_option maxRecDepth 12000 in
private theorem block_865 (m : ℕ) (lo : 865 ≤ m) (hi : m < 913) : ∃ x, test m x = true := by
  exact extractWitness test 865 data_865 (by decide +kernel) m lo (by simpa [data_865] using hi)

private def data_913 : List ℕ := [24, 33, 22, 31, 12, 1, 0, 21, 20, 7, 24, 13, 4, 15, 14, 1, 0, 11, 6, 9, 8, 7, 6, 1, 0, 3, 28, 1, 0, 5, 34, 3, 8, 1, 0, 29, 22, 33, 26, 1, 0, 13, 22, 15, 14, 9, 12, 7]
set_option maxRecDepth 12000 in
private theorem block_913 (m : ℕ) (lo : 913 ≤ m) (hi : m < 961) : ∃ x, test m x = true := by
  exact extractWitness test 913 data_913 (by decide +kernel) m lo (by simpa [data_913] using hi)

private def data_961 : List ℕ := [6, 15, 28, 7, 12, 1, 0, 3, 8, 1, 0, 5, 18, 3, 8, 1, 0, 35, 12, 33, 16, 1, 0, 7, 6, 45, 10, 3, 30, 1, 0, 21, 4, 25, 18, 1, 0, 15, 20, 19, 30, 7, 6, 15, 4, 15, 12, 1]
set_option maxRecDepth 12000 in
private theorem block_961 (m : ℕ) (lo : 961 ≤ m) (hi : m < 1009) : ∃ x, test m x = true := by
  exact extractWitness test 961 data_961 (by decide +kernel) m lo (by simpa [data_961] using hi)

private def data_1009 : List ℕ := [0, 3, 50, 1, 0, 5, 4, 45, 2, 1, 0, 1, 0, 9, 8, 15, 6, 5, 6, 75, 2, 1, 0, 1, 0, 15, 4, 51, 12, 1, 0, 21, 50, 7, 18, 5, 4, 105, 2, 1, 0, 1, 0, 99, 8, 7, 6, 31]
set_option maxRecDepth 12000 in
private theorem block_1009 (m : ℕ) (lo : 1009 ≤ m) (hi : m < 1057) : ∃ x, test m x = true := by
  exact extractWitness test 1009 data_1009 (by decide +kernel) m lo (by simpa [data_1009] using hi)

private def data_1057 : List ℕ := [6, 39, 2, 1, 0, 1, 0, 33, 22, 31, 84, 1, 0, 21, 16, 15, 30, 55, 18, 15, 26, 15, 12, 7, 6, 9, 14, 3, 12, 1, 0, 3, 2, 1, 0, 1, 0, 3, 14, 1, 0, 5, 18, 3, 116, 1, 0, 5]
set_option maxRecDepth 12000 in
private theorem block_1057 (m : ℕ) (lo : 1057 ≤ m) (hi : m < 1105) : ∃ x, test m x = true := by
  exact extractWitness test 1057 data_1057 (by decide +kernel) m lo (by simpa [data_1057] using hi)

private def data_1105 : List ℕ := [12, 171, 56, 1, 0, 13, 40, 39, 4, 3, 36, 1, 0, 33, 32, 3, 60, 1, 0, 57, 26, 165, 36, 1, 0, 21, 20, 19, 54, 17, 18, 15, 34, 13, 12, 23, 40, 9, 20, 7, 6, 5, 4, 15, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_1105 (m : ℕ) (lo : 1105 ≤ m) (hi : m < 1153) : ∃ x, test m x = true := by
  exact extractWitness test 1105 data_1105 (by decide +kernel) m lo (by simpa [data_1105] using hi)

private def data_1153 : List ℕ := [0, 33, 26, 15, 6, 13, 12, 21, 56, 1, 0, 7, 6, 21, 20, 61, 18, 1, 0, 21, 8, 7, 12, 5, 4, 3, 22, 1, 0, 11, 10, 3, 8, 1, 0, 5, 28, 39, 10, 1, 0, 23, 6, 21, 4, 15, 18, 1]
set_option maxRecDepth 12000 in
private theorem block_1153 (m : ℕ) (lo : 1153 ≤ m) (hi : m < 1201) : ∃ x, test m x = true := by
  exact extractWitness test 1153 data_1153 (by decide +kernel) m lo (by simpa [data_1153] using hi)

private def data_1201 : List ℕ := [0, 15, 10, 13, 72, 11, 10, 9, 20, 7, 90, 1, 0, 3, 8, 1, 0, 19, 10, 3, 10, 1, 0, 5, 24, 141, 2, 1, 0, 1, 0, 45, 4, 15, 24, 1, 0, 135, 38, 9, 120, 7, 6, 33, 32, 31, 36, 1]
set_option maxRecDepth 12000 in
private theorem block_1201 (m : ℕ) (lo : 1201 ≤ m) (hi : m < 1249) : ∃ x, test m x = true := by
  exact extractWitness test 1201 data_1201 (by decide +kernel) m lo (by simpa [data_1201] using hi)

private def data_1249 : List ℕ := [0, 27, 40, 7, 6, 5, 24, 21, 20, 1, 0, 17, 30, 15, 14, 13, 12, 61, 10, 15, 20, 7, 6, 5, 4, 3, 2, 1, 0, 1, 0, 3, 10, 1, 0, 13, 4, 15, 2, 1, 0, 1, 0, 9, 14, 3, 12, 1]
set_option maxRecDepth 12000 in
private theorem block_1249 (m : ℕ) (lo : 1249 ≤ m) (hi : m < 1297) : ∃ x, test m x = true := by
  exact extractWitness test 1249 data_1249 (by decide +kernel) m lo (by simpa [data_1249] using hi)

private def data_1297 : List ℕ := [0, 3, 2, 1, 0, 1, 0, 63, 22, 1, 0, 11, 10, 51, 16, 7, 48, 13, 12, 51, 2, 1, 0, 1, 0, 39, 38, 37, 36, 1, 0, 33, 70, 37, 120, 35, 48, 27, 26, 31, 24, 23, 22, 27, 20, 57, 18, 23]
set_option maxRecDepth 12000 in
private theorem block_1297 (m : ℕ) (lo : 1297 ≤ m) (hi : m < 1345) : ∃ x, test m x = true := by
  exact extractWitness test 1297 data_1297 (by decide +kernel) m lo (by simpa [data_1297] using hi)

private def data_1345 : List ℕ := [16, 15, 14, 19, 12, 11, 10, 9, 14, 13, 12, 5, 4, 3, 8, 1, 0, 11, 36, 3, 8, 1, 0, 41, 30, 69, 10, 1, 0, 7, 24, 75, 22, 31, 72, 1, 0, 27, 44, 15, 66, 41, 12, 39, 10, 9, 36, 35]
set_option maxRecDepth 12000 in
private theorem block_1345 (m : ℕ) (lo : 1345 ≤ m) (hi : m < 1393) : ∃ x, test m x = true := by
  exact extractWitness test 1345 data_1345 (by decide +kernel) m lo (by simpa [data_1345] using hi)

private def data_1393 : List ℕ := [6, 15, 28, 31, 30, 1, 0, 9, 46, 7, 6, 5, 22, 21, 16, 1, 0, 13, 16, 15, 14, 13, 12, 31, 6, 9, 8, 3, 60, 1, 0, 3, 2, 1, 0, 1, 0, 3, 20, 1, 0, 5, 4, 45, 16, 1, 0, 7]
set_option maxRecDepth 12000 in
private theorem block_1393 (m : ℕ) (lo : 1393 ≤ m) (hi : m < 1441) : ∃ x, test m x = true := by
  exact extractWitness test 1393 data_1393 (by decide +kernel) m lo (by simpa [data_1393] using hi)

private def data_1441 : List ℕ := [30, 9, 4, 3, 6, 1, 0, 39, 2, 1, 0, 1, 0, 33, 4, 25, 30, 1, 0, 21, 20, 9, 18, 17, 16, 21, 4, 13, 12, 1, 0, 9, 14, 7, 6, 11, 4, 3, 2, 1, 0, 1, 0, 3, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_1441 (m : ℕ) (lo : 1441 ≤ m) (hi : m < 1489) : ∃ x, test m x = true := by
  exact extractWitness test 1441 data_1441 (by decide +kernel) m lo (by simpa [data_1441] using hi)

private def data_1489 : List ℕ := [0, 3, 110, 1, 0, 17, 4, 15, 14, 1, 0, 11, 10, 9, 8, 7, 54, 5, 4, 15, 22, 1, 0, 19, 10, 45, 8, 15, 6, 5, 12, 33, 10, 1, 0, 35, 28, 75, 4, 15, 90, 1, 0, 21, 16, 15, 24, 71]
set_option maxRecDepth 12000 in
private theorem block_1489 (m : ℕ) (lo : 1489 ≤ m) (hi : m < 1537) : ∃ x, test m x = true := by
  exact extractWitness test 1489 data_1489 (by decide +kernel) m lo (by simpa [data_1489] using hi)

private def data_1537 : List ℕ := [30, 21, 58, 3, 30, 1, 0, 27, 8, 21, 6, 1, 0, 3, 20, 1, 0, 5, 4, 45, 10, 1, 0, 7, 6, 21, 4, 7, 6, 1, 0, 33, 10, 1, 0, 7, 6, 33, 26, 21, 6, 1, 0, 27, 40, 1, 0, 13]
set_option maxRecDepth 12000 in
private theorem block_1537 (m : ℕ) (lo : 1537 ≤ m) (hi : m < 1585) : ∃ x, test m x = true := by
  exact extractWitness test 1537 data_1537 (by decide +kernel) m lo (by simpa [data_1537] using hi)

private def data_1585 : List ℕ := [22, 15, 14, 9, 12, 17, 6, 45, 4, 33, 42, 1, 0, 3, 8, 1, 0, 5, 4, 3, 2, 1, 0, 1, 0, 3, 16, 1, 0, 7, 12, 51, 2, 1, 0, 1, 0, 15, 44, 33, 42, 1, 0, 9, 8, 33, 6, 5]
set_option maxRecDepth 12000 in
private theorem block_1585 (m : ℕ) (lo : 1585 ≤ m) (hi : m < 1633) : ∃ x, test m x = true := by
  exact extractWitness test 1585 data_1585 (by decide +kernel) m lo (by simpa [data_1585] using hi)

private def data_1633 : List ℕ := [34, 87, 32, 1, 0, 19, 28, 57, 160, 15, 78, 25, 12, 21, 10, 15, 18, 7, 16, 15, 4, 3, 66, 1, 0, 51, 8, 3, 6, 1, 0, 33, 2, 1, 0, 1, 0, 27, 26, 21, 36, 23, 18, 45, 16, 19, 18, 29]
set_option maxRecDepth 12000 in
private theorem block_1633 (m : ℕ) (lo : 1633 ≤ m) (hi : m < 1681) : ∃ x, test m x = true := by
  exact extractWitness test 1633 data_1633 (by decide +kernel) m lo (by simpa [data_1633] using hi)

private def data_1681 : List ℕ := [60, 15, 10, 25, 48, 61, 6, 21, 8, 3, 30, 1, 0, 27, 2, 1, 0, 1, 0, 21, 40, 19, 18, 17, 4, 15, 26, 1, 0, 11, 10, 21, 8, 33, 18, 5, 4, 105, 2, 1, 0, 1, 0, 63, 8, 15, 84, 5]
set_option maxRecDepth 12000 in
private theorem block_1681 (m : ℕ) (lo : 1681 ≤ m) (hi : m < 1729) : ∃ x, test m x = true := by
  exact extractWitness test 1681 data_1681 (by decide +kernel) m lo (by simpa [data_1681] using hi)

private def data_1729 : List ℕ := [12, 81, 10, 1, 0, 7, 12, 51, 4, 3, 132, 1, 0, 45, 4, 3, 66, 1, 0, 63, 98, 3, 60, 1, 0, 33, 22, 91, 30, 1, 0, 111, 16, 15, 24, 13, 18, 21, 10, 15, 42, 19, 16, 15, 4, 3, 48, 1]
set_option maxRecDepth 12000 in
private theorem block_1729 (m : ℕ) (lo : 1729 ≤ m) (hi : m < 1777) : ∃ x, test m x = true := by
  exact extractWitness test 1729 data_1729 (by decide +kernel) m lo (by simpa [data_1729] using hi)

private def data_1777 : List ℕ := [0, 45, 10, 3, 126, 1, 0, 93, 2, 1, 0, 1, 0, 33, 40, 9, 30, 17, 6, 51, 14, 25, 72, 1, 0, 21, 8, 85, 18, 5, 4, 39, 22, 1, 0, 11, 10, 33, 8, 31, 54, 13, 42, 27, 56, 1, 0, 7]
set_option maxRecDepth 12000 in
private theorem block_1777 (m : ℕ) (lo : 1777 ≤ m) (hi : m < 1825) : ∃ x, test m x = true := by
  exact extractWitness test 1777 data_1777 (by decide +kernel) m lo (by simpa [data_1777] using hi)

private def data_1825 : List ℕ := [6, 21, 46, 33, 18, 1, 0, 57, 14, 13, 12, 31, 70, 33, 50, 7, 6, 5, 34, 63, 26, 1, 0, 13, 12, 27, 10, 9, 48, 17, 12, 15, 4, 3, 12, 1, 0, 15, 4, 3, 6, 1, 0, 3, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_1825 (m : ℕ) (lo : 1825 ≤ m) (hi : m < 1873) : ∃ x, test m x = true := by
  exact extractWitness test 1825 data_1825 (by decide +kernel) m lo (by simpa [data_1825] using hi)

private def data_1873 : List ℕ := [0, 15, 2, 1, 0, 1, 0, 27, 20, 7, 18, 47, 4, 15, 14, 1, 0, 11, 40, 9, 14, 13, 6, 11, 4, 3, 52, 1, 0, 47, 10, 3, 28, 1, 0, 5, 22, 21, 20, 1, 0, 17, 18, 15, 14, 13, 12, 13]
set_option maxRecDepth 12000 in
private theorem block_1873 (m : ℕ) (lo : 1873 ≤ m) (hi : m < 1921) : ∃ x, test m x = true := by
  exact extractWitness test 1873 data_1873 (by decide +kernel) m lo (by simpa [data_1873] using hi)

private def data_1921 : List ℕ := [66, 9, 8, 7, 48, 5, 22, 69, 2, 1, 0, 1, 0, 63, 14, 15, 12, 35, 10, 39, 46, 31, 6, 7, 28, 51, 2, 1, 0, 1, 0, 21, 34, 25, 24, 31, 16, 21, 40, 13, 36, 11, 10, 75, 8, 31, 6, 5]
set_option maxRecDepth 12000 in
private theorem block_1921 (m : ℕ) (lo : 1921 ≤ m) (hi : m < 1969) : ∃ x, test m x = true := by
  exact extractWitness test 1921 data_1921 (by decide +kernel) m lo (by simpa [data_1921] using hi)

private def data_1969 : List ℕ := [10, 3, 26, 1, 0, 5, 22, 21, 20, 1, 0, 7, 6, 15, 4, 3, 12, 1, 0, 9, 8, 3, 6, 1, 0, 3, 2, 1, 0, 1, 0, 27, 26, 1, 0, 7, 64, 21, 62, 3, 18, 1, 0, 15, 4, 15, 24, 1]
set_option maxRecDepth 12000 in
private theorem block_1969 (m : ℕ) (lo : 1969 ≤ m) (hi : m < 2017) : ∃ x, test m x = true := by
  exact extractWitness test 1969 data_1969 (by decide +kernel) m lo (by simpa [data_1969] using hi)

private def data_2017 : List ℕ := [0, 9, 8, 7, 120, 17, 4, 45, 2, 1, 0, 1, 0, 9, 56, 7, 6, 35, 28, 51, 16, 1, 0, 43, 46, 69, 10, 37, 24, 35, 6, 15, 50, 19, 36, 1, 0, 45, 14, 55, 24, 5, 22, 3, 50, 1, 0, 5]
set_option maxRecDepth 12000 in
private theorem block_2017 (m : ℕ) (lo : 2017 ≤ m) (hi : m < 2065) : ∃ x, test m x = true := by
  exact extractWitness test 2017 data_2017 (by decide +kernel) m lo (by simpa [data_2017] using hi)

private def data_2065 : List ℕ := [4, 45, 20, 1, 0, 13, 40, 9, 8, 13, 6, 35, 6, 3, 2, 1, 0, 1, 0, 15, 2, 1, 0, 1, 0, 21, 40, 7, 6, 17, 4, 141, 14, 1, 0, 11, 30, 39, 10, 7, 6, 5, 6, 21, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_2065 (m : ℕ) (lo : 2065 ≤ m) (hi : m < 2113) : ∃ x, test m x = true := by
  exact extractWitness test 2065 data_2065 (by decide +kernel) m lo (by simpa [data_2065] using hi)

private def data_2113 : List ℕ := [0, 15, 14, 15, 24, 11, 120, 33, 10, 9, 18, 13, 4, 15, 2, 1, 0, 1, 0, 9, 28, 3, 18, 1, 0, 69, 2, 1, 0, 1, 0, 63, 34, 15, 90, 31, 12, 57, 10, 1, 0, 7, 24, 141, 46, 81, 48, 1]
set_option maxRecDepth 12000 in
private theorem block_2113 (m : ℕ) (lo : 2113 ≤ m) (hi : m < 2161) : ∃ x, test m x = true := by
  exact extractWitness test 2113 data_2113 (by decide +kernel) m lo (by simpa [data_2113] using hi)

private def data_2161 : List ℕ := [0, 105, 44, 15, 42, 41, 12, 75, 10, 9, 36, 7, 34, 63, 64, 31, 96, 1, 0, 27, 26, 57, 30, 23, 28, 51, 34, 19, 48, 23, 16, 15, 10, 45, 12, 41, 10, 15, 22, 43, 6, 1, 0, 3, 8, 1, 0, 13]
set_option maxRecDepth 12000 in
private theorem block_2161 (m : ℕ) (lo : 2161 ≤ m) (hi : m < 2209) : ∃ x, test m x = true := by
  exact extractWitness test 2161 data_2161 (by decide +kernel) m lo (by simpa [data_2161] using hi)

private def data_2209 : List ℕ := [30, 27, 10, 1, 0, 37, 6, 21, 20, 19, 18, 1, 0, 15, 44, 13, 18, 11, 12, 9, 8, 9, 6, 7, 6, 3, 2, 1, 0, 1, 0, 27, 10, 1, 0, 7, 6, 21, 20, 19, 60, 1, 0, 15, 28, 13, 12, 11]
set_option maxRecDepth 12000 in
private theorem block_2209 (m : ℕ) (lo : 2209 ≤ m) (hi : m < 2257) : ∃ x, test m x = true := by
  exact extractWitness test 2209 data_2209 (by decide +kernel) m lo (by simpa [data_2209] using hi)

private def data_2257 : List ℕ := [10, 9, 50, 7, 6, 5, 30, 3, 2, 1, 0, 1, 0, 27, 10, 1, 0, 23, 6, 75, 4, 3, 60, 1, 0, 27, 10, 3, 24, 1, 0, 21, 20, 7, 90, 1, 0, 63, 16, 1, 0, 13, 10, 9, 50, 7, 6, 35]
set_option maxRecDepth 12000 in
private theorem block_2257 (m : ℕ) (lo : 2257 ≤ m) (hi : m < 2305) : ∃ x, test m x = true := by
  exact extractWitness test 2257 data_2257 (by decide +kernel) m lo (by simpa [data_2257] using hi)

private def data_2305 : List ℕ := [6, 105, 2, 1, 0, 1, 0, 21, 20, 25, 42, 35, 22, 15, 20, 27, 30, 19, 10, 15, 8, 15, 24, 19, 12, 3, 20, 1, 0, 7, 4, 21, 2, 1, 0, 1, 0, 9, 14, 7, 6, 1, 0, 3, 22, 1, 0, 5]
set_option maxRecDepth 12000 in
private theorem block_2305 (m : ℕ) (lo : 2305 ≤ m) (hi : m < 2353) : ∃ x, test m x = true := by
  exact extractWitness test 2305 data_2305 (by decide +kernel) m lo (by simpa [data_2305] using hi)

private def data_2353 : List ℕ := [18, 27, 34, 1, 0, 19, 12, 21, 16, 21, 18, 77, 16, 15, 4, 3, 42, 1, 0, 45, 4, 3, 6, 1, 0, 21, 2, 1, 0, 1, 0, 15, 26, 25, 6, 1, 0, 3, 20, 1, 0, 17, 4, 15, 14, 1, 0, 11]
set_option maxRecDepth 12000 in
private theorem block_2353 (m : ℕ) (lo : 2353 ≤ m) (hi : m < 2401) : ∃ x, test m x = true := by
  exact extractWitness test 2353 data_2353 (by decide +kernel) m lo (by simpa [data_2353] using hi)

private def data_2401 : List ℕ := [16, 21, 8, 43, 6, 35, 4, 3, 8, 1, 0, 5, 90, 3, 52, 1, 0, 29, 22, 21, 16, 1, 0, 13, 22, 105, 40, 19, 18, 11, 6, 15, 26, 43, 12, 1, 0, 3, 8, 1, 0, 5, 4, 33, 28, 1, 0, 83]
set_option maxRecDepth 12000 in
private theorem block_2401 (m : ℕ) (lo : 2401 ≤ m) (hi : m < 2449) : ∃ x, test m x = true := by
  exact extractWitness test 2401 data_2401 (by decide +kernel) m lo (by simpa [data_2401] using hi)

private def data_2449 : List ℕ := [10, 9, 16, 15, 78, 85, 22, 21, 10, 1, 0, 17, 96, 15, 14, 3, 12, 1, 0, 9, 70, 33, 120, 1, 0, 105, 28, 1, 0, 43, 42, 51, 176, 39, 48, 37, 58, 171, 34, 15, 42, 13, 30, 39, 10, 37, 48, 25]
set_option maxRecDepth 12000 in
private theorem block_2449 (m : ℕ) (lo : 2449 ≤ m) (hi : m < 2497) : ∃ x, test m x = true := by
  exact extractWitness test 2449 data_2449 (by decide +kernel) m lo (by simpa [data_2449] using hi)

private def data_2497 : List ℕ := [42, 45, 40, 31, 90, 1, 0, 117, 26, 15, 24, 13, 42, 111, 40, 9, 18, 17, 6, 15, 14, 13, 12, 1, 0, 21, 28, 15, 54, 5, 4, 15, 28, 1, 0, 77, 10, 57, 4, 175, 120, 1, 0, 3, 16, 1, 0, 7]
set_option maxRecDepth 12000 in
private theorem block_2497 (m : ℕ) (lo : 2497 ≤ m) (hi : m < 2545) : ∃ x, test m x = true := by
  exact extractWitness test 2497 data_2497 (by decide +kernel) m lo (by simpa [data_2497] using hi)

private def data_2545 : List ℕ := [12, 75, 2, 1, 0, 1, 0, 39, 26, 37, 36, 1, 0, 21, 32, 97, 30, 17, 16, 15, 56, 25, 12, 11, 52, 21, 20, 7, 6, 43, 4, 15, 16, 1, 0, 13, 36, 9, 8, 7, 6, 31, 46, 33, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_2545 (m : ℕ) (lo : 2545 ≤ m) (hi : m < 2593) : ∃ x, test m x = true := by
  exact extractWitness test 2545 data_2545 (by decide +kernel) m lo (by simpa [data_2545] using hi)

private def data_2593 : List ℕ := [0, 15, 14, 21, 12, 11, 10, 21, 16, 19, 18, 53, 4, 171, 10, 1, 0, 7, 6, 9, 8, 7, 18, 1, 0, 15, 40, 1, 0, 35, 34, 87, 8, 21, 6, 29, 18, 27, 16, 1, 0, 13, 22, 51, 20, 9, 18, 7]
set_option maxRecDepth 12000 in
private theorem block_2593 (m : ℕ) (lo : 2593 ≤ m) (hi : m < 2641) : ∃ x, test m x = true := by
  exact extractWitness test 2593 data_2593 (by decide +kernel) m lo (by simpa [data_2593] using hi)

private def data_2641 : List ℕ := [6, 21, 4, 27, 12, 1, 0, 9, 8, 7, 6, 5, 6, 3, 2, 1, 0, 1, 0, 27, 16, 1, 0, 7, 28, 45, 4, 3, 60, 1, 0, 15, 4, 3, 12, 1, 0, 15, 20, 3, 30, 1, 0, 3, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_2641 (m : ℕ) (lo : 2641 ≤ m) (hi : m < 2689) : ∃ x, test m x = true := by
  exact extractWitness test 2641 data_2641 (by decide +kernel) m lo (by simpa [data_2641] using hi)

private def data_2689 : List ℕ := [0, 3, 76, 1, 0, 5, 4, 45, 10, 1, 0, 7, 10, 51, 4, 3, 6, 1, 0, 33, 2, 1, 0, 1, 0, 15, 4, 81, 12, 1, 0, 9, 20, 9, 30, 5, 4, 231, 2, 1, 0, 1, 0, 57, 8, 33, 54, 31]
set_option maxRecDepth 12000 in
private theorem block_2689 (m : ℕ) (lo : 2689 ≤ m) (hi : m < 2737) : ∃ x, test m x = true := by
  exact extractWitness test 2689 data_2689 (by decide +kernel) m lo (by simpa [data_2689] using hi)

private def data_2737 : List ℕ := [4, 15, 52, 1, 0, 7, 10, 33, 22, 21, 90, 1, 0, 39, 110, 1, 0, 43, 34, 105, 10, 19, 18, 17, 6, 27, 28, 25, 12, 1, 0, 21, 8, 7, 30, 5, 4, 15, 14, 1, 0, 23, 10, 9, 16, 55, 6, 7]
set_option maxRecDepth 12000 in
private theorem block_2737 (m : ℕ) (lo : 2737 ≤ m) (hi : m < 2785) : ∃ x, test m x = true := by
  exact extractWitness test 2737 data_2737 (by decide +kernel) m lo (by simpa [data_2737] using hi)

private def data_2785 : List ℕ := [4, 15, 2, 1, 0, 1, 0, 45, 8, 3, 24, 1, 0, 141, 2, 1, 0, 1, 0, 57, 14, 31, 120, 25, 10, 27, 116, 7, 24, 23, 22, 21, 20, 1, 0, 17, 40, 75, 14, 55, 12, 35, 10, 9, 22, 7, 66, 1]
set_option maxRecDepth 12000 in
private theorem block_2785 (m : ℕ) (lo : 2785 ≤ m) (hi : m < 2833) : ∃ x, test m x = true := by
  exact extractWitness test 2785 data_2785 (by decide +kernel) m lo (by simpa [data_2785] using hi)

private def data_2833 : List ℕ := [0, 3, 22, 1, 0, 41, 18, 57, 46, 1, 0, 53, 34, 165, 40, 3, 48, 1, 0, 27, 8, 7, 72, 1, 0, 21, 20, 1, 0, 95, 16, 15, 14, 21, 12, 19, 10, 39, 26, 31, 6, 35, 12, 51, 80, 1, 0, 17]
set_option maxRecDepth 12000 in
private theorem block_2833 (m : ℕ) (lo : 2833 ≤ m) (hi : m < 2881) : ∃ x, test m x = true := by
  exact extractWitness test 2833 data_2833 (by decide +kernel) m lo (by simpa [data_2833] using hi)

private def data_2881 : List ℕ := [6, 21, 14, 43, 18, 1, 0, 9, 8, 7, 6, 5, 4, 3, 32, 1, 0, 11, 10, 3, 56, 1, 0, 23, 12, 21, 20, 1, 0, 43, 16, 15, 14, 13, 24, 1, 0, 9, 20, 7, 6, 41, 4, 33, 14, 1, 0, 11]
set_option maxRecDepth 12000 in
private theorem block_2881 (m : ℕ) (lo : 2881 ≤ m) (hi : m < 2929) : ∃ x, test m x = true := by
  exact extractWitness test 2881 data_2881 (by decide +kernel) m lo (by simpa [data_2881] using hi)

private def data_2929 : List ℕ := [70, 9, 26, 21, 6, 23, 18, 255, 26, 1, 0, 13, 70, 15, 20, 27, 12, 11, 16, 21, 22, 7, 60, 1, 0, 3, 8, 1, 0, 11, 42, 3, 10, 1, 0, 73, 6, 225, 2, 1, 0, 1, 0, 27, 64, 45, 36, 35]
set_option maxRecDepth 12000 in
private theorem block_2929 (m : ℕ) (lo : 2929 ≤ m) (hi : m < 2977) : ∃ x, test m x = true := by
  exact extractWitness test 2929 data_2929 (by decide +kernel) m lo (by simpa [data_2929] using hi)

private def data_2977 : List ℕ := [22, 45, 22, 57, 30, 17, 18, 15, 14, 55, 36, 11, 10, 33, 20, 7, 48, 5, 4, 15, 2, 1, 0, 1]
set_option maxRecDepth 12000 in
private theorem block_2977 (m : ℕ) (lo : 2977 ≤ m) (hi : m < 3001) : ∃ x, test m x = true := by
  exact extractWitness test 2977 data_2977 (by decide +kernel) m lo (by simpa [data_2977] using hi)

private theorem covered (m : ℕ) (lo : 1 ≤ m) (hi : m < 3001) : ∃ x, test m x = true := by
  by_cases cut_1489 : m < 1489
  · by_cases cut_721 : m < 721
    · by_cases cut_337 : m < 337
      · by_cases cut_145 : m < 145
        · by_cases cut_49 : m < 49
          · exact block_1 m (by omega) (by omega)
          · by_cases cut_97 : m < 97
            · exact block_49 m (by omega) (by omega)
            · exact block_97 m (by omega) (by omega)
        · by_cases cut_241 : m < 241
          · by_cases cut_193 : m < 193
            · exact block_145 m (by omega) (by omega)
            · exact block_193 m (by omega) (by omega)
          · by_cases cut_289 : m < 289
            · exact block_241 m (by omega) (by omega)
            · exact block_289 m (by omega) (by omega)
      · by_cases cut_529 : m < 529
        · by_cases cut_433 : m < 433
          · by_cases cut_385 : m < 385
            · exact block_337 m (by omega) (by omega)
            · exact block_385 m (by omega) (by omega)
          · by_cases cut_481 : m < 481
            · exact block_433 m (by omega) (by omega)
            · exact block_481 m (by omega) (by omega)
        · by_cases cut_625 : m < 625
          · by_cases cut_577 : m < 577
            · exact block_529 m (by omega) (by omega)
            · exact block_577 m (by omega) (by omega)
          · by_cases cut_673 : m < 673
            · exact block_625 m (by omega) (by omega)
            · exact block_673 m (by omega) (by omega)
    · by_cases cut_1105 : m < 1105
      · by_cases cut_913 : m < 913
        · by_cases cut_817 : m < 817
          · by_cases cut_769 : m < 769
            · exact block_721 m (by omega) (by omega)
            · exact block_769 m (by omega) (by omega)
          · by_cases cut_865 : m < 865
            · exact block_817 m (by omega) (by omega)
            · exact block_865 m (by omega) (by omega)
        · by_cases cut_1009 : m < 1009
          · by_cases cut_961 : m < 961
            · exact block_913 m (by omega) (by omega)
            · exact block_961 m (by omega) (by omega)
          · by_cases cut_1057 : m < 1057
            · exact block_1009 m (by omega) (by omega)
            · exact block_1057 m (by omega) (by omega)
      · by_cases cut_1297 : m < 1297
        · by_cases cut_1201 : m < 1201
          · by_cases cut_1153 : m < 1153
            · exact block_1105 m (by omega) (by omega)
            · exact block_1153 m (by omega) (by omega)
          · by_cases cut_1249 : m < 1249
            · exact block_1201 m (by omega) (by omega)
            · exact block_1249 m (by omega) (by omega)
        · by_cases cut_1393 : m < 1393
          · by_cases cut_1345 : m < 1345
            · exact block_1297 m (by omega) (by omega)
            · exact block_1345 m (by omega) (by omega)
          · by_cases cut_1441 : m < 1441
            · exact block_1393 m (by omega) (by omega)
            · exact block_1441 m (by omega) (by omega)
  · by_cases cut_2257 : m < 2257
    · by_cases cut_1873 : m < 1873
      · by_cases cut_1681 : m < 1681
        · by_cases cut_1585 : m < 1585
          · by_cases cut_1537 : m < 1537
            · exact block_1489 m (by omega) (by omega)
            · exact block_1537 m (by omega) (by omega)
          · by_cases cut_1633 : m < 1633
            · exact block_1585 m (by omega) (by omega)
            · exact block_1633 m (by omega) (by omega)
        · by_cases cut_1777 : m < 1777
          · by_cases cut_1729 : m < 1729
            · exact block_1681 m (by omega) (by omega)
            · exact block_1729 m (by omega) (by omega)
          · by_cases cut_1825 : m < 1825
            · exact block_1777 m (by omega) (by omega)
            · exact block_1825 m (by omega) (by omega)
      · by_cases cut_2065 : m < 2065
        · by_cases cut_1969 : m < 1969
          · by_cases cut_1921 : m < 1921
            · exact block_1873 m (by omega) (by omega)
            · exact block_1921 m (by omega) (by omega)
          · by_cases cut_2017 : m < 2017
            · exact block_1969 m (by omega) (by omega)
            · exact block_2017 m (by omega) (by omega)
        · by_cases cut_2161 : m < 2161
          · by_cases cut_2113 : m < 2113
            · exact block_2065 m (by omega) (by omega)
            · exact block_2113 m (by omega) (by omega)
          · by_cases cut_2209 : m < 2209
            · exact block_2161 m (by omega) (by omega)
            · exact block_2209 m (by omega) (by omega)
    · by_cases cut_2641 : m < 2641
      · by_cases cut_2449 : m < 2449
        · by_cases cut_2353 : m < 2353
          · by_cases cut_2305 : m < 2305
            · exact block_2257 m (by omega) (by omega)
            · exact block_2305 m (by omega) (by omega)
          · by_cases cut_2401 : m < 2401
            · exact block_2353 m (by omega) (by omega)
            · exact block_2401 m (by omega) (by omega)
        · by_cases cut_2545 : m < 2545
          · by_cases cut_2497 : m < 2497
            · exact block_2449 m (by omega) (by omega)
            · exact block_2497 m (by omega) (by omega)
          · by_cases cut_2593 : m < 2593
            · exact block_2545 m (by omega) (by omega)
            · exact block_2593 m (by omega) (by omega)
      · by_cases cut_2833 : m < 2833
        · by_cases cut_2737 : m < 2737
          · by_cases cut_2689 : m < 2689
            · exact block_2641 m (by omega) (by omega)
            · exact block_2689 m (by omega) (by omega)
          · by_cases cut_2785 : m < 2785
            · exact block_2737 m (by omega) (by omega)
            · exact block_2785 m (by omega) (by omega)
        · by_cases cut_2929 : m < 2929
          · by_cases cut_2881 : m < 2881
            · exact block_2833 m (by omega) (by omega)
            · exact block_2881 m (by omega) (by omega)
          · by_cases cut_2977 : m < 2977
            · exact block_2929 m (by omega) (by omega)
            · exact block_2977 m (by omega) (by omega)

end OMA.Tables_oeis_a204065_R1_H1

open OMA.Tables_oeis_a204065_R1_H1

theorem OMA.solution : OMA.R_oeis_a204065_R1.H1 := by
  intro n hn hhi h1 h21 h326 h341 h626
  obtain ⟨k, hk⟩ := covered n hn (by omega)
  have hc : n ∈ ([1,21,326,341,626] : List ℕ) ∨
      (1600*k)^2 < n * (69 * bits n)^2 ∧ isPrimeB (n+k) = true ∧ isPrimeB (n+k^2) = true := of_decide_eq_true hk
  rcases hc with h | ⟨hb,hp,hq⟩
  · simp [h1,h21,h326,h341,h626] at h
  · exact ⟨k, bound_witness n k hn hb, isPrimeB_spec hp, isPrimeB_spec hq⟩
