import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1
import Mathlib.Tactic.NormNum

-- Step HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `HardyLittlewood.second_hardy_littlewood_conjecture.R2.H1.R1.H1`

Establishes the global 210-wheel upper bound `π (x + y) ≤ π x + (8 * y + 98) / 35` for all
`7 ≤ x`, `y : ℕ`, and discharges `(8 * y + 98) / 35 ≤ π y` for every `69 ≤ y ≤ 123`:
1. Every prime `p > 7` is coprime to `210 = 2 * 3 * 5 * 7`, so
   `π (x + y) - π x ≤ F (x + y + 1) - F (x + 1)` where `F` counts integers coprime to `210`.
2. A linear single-pass scan over `0 ≤ r ≤ 210` proves `8 * r ≤ 35 * F r + 53` and
   `35 * F r ≤ 8 * r + 45`; 210-periodicity `F (n + 210) = F n + 48` (with `8 * 210 = 35 * 48`)
   extends both inequalities to all `n : ℕ`, giving `35 * (F (x + y + 1) - F (x + 1)) ≤ 8 * y + 98`.
3. Chaining the 30 primes `2, 3, ..., 113` via `Nat.monotone_primeCounting` and `Nat.count_succ`
   proves the lower bounds `19 ≤ π 67`, ..., `30 ≤ π 113`, closing `(8 * y + 98) / 35 ≤ π y` on
   all `69 ≤ y ≤ 123`.
-/

namespace OMA.HardyLittlewoodWheel210H1

open scoped Nat.Prime

private def cop210b (k : ℕ) : Bool :=
  k % 2 != 0 && k % 3 != 0 && k % 5 != 0 && k % 7 != 0

private def checkWheel : ℕ → ℕ → ℕ → Bool
  | 0, r, c => decide (8 * r ≤ 35 * c + 53 ∧ 35 * c ≤ 8 * r + 45)
  | fuel + 1, r, c =>
    decide (8 * r ≤ 35 * c + 53 ∧ 35 * c ≤ 8 * r + 45) &&
    checkWheel fuel (r + 1) (c + if cop210b r = true then 1 else 0)

private lemma checkWheel_210 : checkWheel 210 0 0 = true := by decide

private lemma checkWheel_sound :
    ∀ fuel r : ℕ,
      checkWheel fuel r (Nat.count (fun k => cop210b k = true) r) = true →
      ∀ j : ℕ, j ≤ fuel →
        8 * (r + j) ≤ 35 * Nat.count (fun k => cop210b k = true) (r + j) + 53 ∧
        35 * Nat.count (fun k => cop210b k = true) (r + j) ≤ 8 * (r + j) + 45 := by
  intro fuel
  induction fuel with
  | zero =>
    intro r h j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa [checkWheel] using h
  | succ fuel ih =>
    intro r h j hj
    simp only [checkWheel, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa using h.1
    · have hstep : Nat.count (fun k => cop210b k = true) (r + 1) =
          Nat.count (fun k => cop210b k = true) r + if cop210b r = true then 1 else 0 :=
        Nat.count_succ (fun k => cop210b k = true) r
      rw [← hstep] at h
      have hrec := ih (r + 1) h.2 (j - 1) (by omega)
      have hadd : r + 1 + (j - 1) = r + j := by omega
      rwa [hadd] at hrec

private lemma cop210b_add_210 (k : ℕ) : cop210b (k + 210) = cop210b k := by
  simp only [cop210b]
  have h2 : (k + 210) % 2 = k % 2 := by omega
  have h3 : (k + 210) % 3 = k % 3 := by omega
  have h5 : (k + 210) % 5 = k % 5 := by omega
  have h7 : (k + 210) % 7 = k % 7 := by omega
  rw [h2, h3, h5, h7]

private def countCopAcc : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, r, acc => countCopAcc fuel (r + 1) (acc + if cop210b r = true then 1 else 0)

private lemma countCopAcc_eq (fuel r : ℕ) :
    countCopAcc fuel r (Nat.count (fun k => cop210b k = true) r) =
      Nat.count (fun k => cop210b k = true) (r + fuel) := by
  induction fuel generalizing r with
  | zero => simp [countCopAcc]
  | succ fuel ih =>
    simp only [countCopAcc]
    rw [← Nat.count_succ (fun k => cop210b k = true) r, ih (r + 1)]
    congr 1
    omega

private lemma countCopAcc_add (a b r acc : ℕ) :
    countCopAcc (a + b) r acc = countCopAcc b (r + a) (countCopAcc a r acc) := by
  induction a generalizing r acc with
  | zero => simp [countCopAcc]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [countCopAcc]
    rw [ih (r + 1)]
    congr 1
    omega

private lemma count_cop210_210 : Nat.count (fun k => cop210b k = true) 210 = 48 := by
  have h1 := countCopAcc_eq 210 0
  simp only [Nat.count_zero, Nat.zero_add] at h1
  rw [← h1]
  have s1 : countCopAcc 30 0 0 = 7 := by decide
  have s2 : countCopAcc 30 30 7 = 14 := by decide
  have s3 : countCopAcc 30 60 14 = 21 := by decide
  have s4 : countCopAcc 30 90 21 = 27 := by decide
  have s5 : countCopAcc 30 120 27 = 34 := by decide
  have s6 : countCopAcc 30 150 34 = 41 := by decide
  have s7 : countCopAcc 30 180 41 = 48 := by decide
  rw [show (210 : ℕ) = 30 + 180 by rfl, countCopAcc_add, s1,
      show (180 : ℕ) = 30 + 150 by rfl, countCopAcc_add, s2,
      show (150 : ℕ) = 30 + 120 by rfl, countCopAcc_add, s3,
      show (120 : ℕ) = 30 + 90 by rfl, countCopAcc_add, s4,
      show (90 : ℕ) = 30 + 60 by rfl, countCopAcc_add, s5,
      show (60 : ℕ) = 30 + 30 by rfl, countCopAcc_add, s6]
  exact s7

private lemma count_cop210_add_210 (n : ℕ) :
    Nat.count (fun k => cop210b k = true) (n + 210) =
      Nat.count (fun k => cop210b k = true) n + 48 := by
  induction n with
  | zero =>
    simpa using count_cop210_210
  | succ n ih =>
    rw [show n + 1 + 210 = (n + 210) + 1 by omega, Nat.count_succ, cop210b_add_210, ih,
        Nat.count_succ]
    omega

private lemma count_cop210_discrepancy :
    ∀ n : ℕ,
      8 * n ≤ 35 * Nat.count (fun k => cop210b k = true) n + 53 ∧
      35 * Nat.count (fun k => cop210b k = true) n ≤ 8 * n + 45 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 210
    · have h0 : checkWheel 210 0 (Nat.count (fun k => cop210b k = true) 0) = true := by
        simpa [Nat.count_zero] using checkWheel_210
      simpa using checkWheel_sound 210 0 h0 n hn
    · have hlt : n - 210 < n := by omega
      have hprev := ih (n - 210) hlt
      have hsplit : n = (n - 210) + 210 := by omega
      have hper := count_cop210_add_210 (n - 210)
      rw [← hsplit] at hper
      omega

private lemma pi_add_le_count_diff (x y : ℕ) (hx : 7 ≤ x) :
    π (x + y) + Nat.count (fun k => cop210b k = true) (x + 1) ≤
      π x + Nat.count (fun k => cop210b k = true) (x + y + 1) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hpi : π (x + (y + 1)) = π (x + y) + if (x + y + 1).Prime then 1 else 0 :=
      Nat.count_succ _ _
    have hcnt : Nat.count (fun k => cop210b k = true) (x + (y + 1) + 1) =
        Nat.count (fun k => cop210b k = true) (x + y + 1) +
          if cop210b (x + y + 1) = true then 1 else 0 := by
      rw [show x + (y + 1) + 1 = (x + y + 1) + 1 by omega]
      exact Nat.count_succ _ _
    rw [hpi, hcnt]
    by_cases hp : (x + y + 1).Prime
    · have hd : ∀ d : ℕ, 2 ≤ d → d ≤ 7 → ¬ d ∣ x + y + 1 := by
        intro d hd2 hd7 hdiv
        rcases hp.eq_one_or_self_of_dvd d hdiv with h | h <;> omega
      have h2 : (x + y + 1) % 2 = 1 := by
        have h2ne : (x + y + 1) % 2 ≠ 0 :=
          fun h => hd 2 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
        omega
      have h3 : (x + y + 1) % 3 ≠ 0 :=
        fun h => hd 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
      have h5 : (x + y + 1) % 5 ≠ 0 :=
        fun h => hd 5 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
      have h7 : (x + y + 1) % 7 ≠ 0 :=
        fun h => hd 7 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero h)
      have hcop : cop210b (x + y + 1) = true := by
        simp [cop210b, h2, h3, h5, h7]
      rw [if_pos hp, if_pos hcop]
      omega
    · rw [if_neg hp]
      split <;> omega

private lemma wheel210_linear_bound (x y : ℕ) (hx : 7 ≤ x) :
    π (x + y) ≤ π x + (8 * y + 98) / 35 := by
  have hdiff := pi_add_le_count_diff x y hx
  have hlo := (count_cop210_discrepancy (x + 1)).1
  have hhi := (count_cop210_discrepancy (x + y + 1)).2
  have hmod : (8 * y + 98) % 35 < 35 := Nat.mod_lt _ (by decide)
  have hdiv : 35 * ((8 * y + 98) / 35) + (8 * y + 98) % 35 = 8 * y + 98 :=
    Nat.div_add_mod (8 * y + 98) 35
  omega

private lemma pi_step {a b k : ℕ} (ha : k ≤ π a) (hab : a < b) (hb : b.Prime) :
    k + 1 ≤ π b := by
  have h1 : π a ≤ π (b - 1) := Nat.monotone_primeCounting (by omega)
  have h2 : π ((b - 1) + 1) = π (b - 1) + if ((b - 1) + 1).Prime then 1 else 0 :=
    Nat.count_succ _ _
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b), if_pos hb] at h2
  omega

private lemma linear_le_pi_range (y : ℕ) (hy69 : 69 ≤ y) (hy123 : y ≤ 123) :
    (8 * y + 98) / 35 ≤ π y := by
  have p0 : 0 ≤ π 1 := Nat.zero_le _
  have p1 : 1 ≤ π 2 := pi_step p0 (by omega) (by norm_num)
  have p2 : 2 ≤ π 3 := pi_step p1 (by omega) (by norm_num)
  have p3 : 3 ≤ π 5 := pi_step p2 (by omega) (by norm_num)
  have p4 : 4 ≤ π 7 := pi_step p3 (by omega) (by norm_num)
  have p5 : 5 ≤ π 11 := pi_step p4 (by omega) (by norm_num)
  have p6 : 6 ≤ π 13 := pi_step p5 (by omega) (by norm_num)
  have p7 : 7 ≤ π 17 := pi_step p6 (by omega) (by norm_num)
  have p8 : 8 ≤ π 19 := pi_step p7 (by omega) (by norm_num)
  have p9 : 9 ≤ π 23 := pi_step p8 (by omega) (by norm_num)
  have p10 : 10 ≤ π 29 := pi_step p9 (by omega) (by norm_num)
  have p11 : 11 ≤ π 31 := pi_step p10 (by omega) (by norm_num)
  have p12 : 12 ≤ π 37 := pi_step p11 (by omega) (by norm_num)
  have p13 : 13 ≤ π 41 := pi_step p12 (by omega) (by norm_num)
  have p14 : 14 ≤ π 43 := pi_step p13 (by omega) (by norm_num)
  have p15 : 15 ≤ π 47 := pi_step p14 (by omega) (by norm_num)
  have p16 : 16 ≤ π 53 := pi_step p15 (by omega) (by norm_num)
  have p17 : 17 ≤ π 59 := pi_step p16 (by omega) (by norm_num)
  have p18 : 18 ≤ π 61 := pi_step p17 (by omega) (by norm_num)
  have p19 : 19 ≤ π 67 := pi_step p18 (by omega) (by norm_num)
  have p20 : 20 ≤ π 71 := pi_step p19 (by omega) (by norm_num)
  have p21 : 21 ≤ π 73 := pi_step p20 (by omega) (by norm_num)
  have p22 : 22 ≤ π 79 := pi_step p21 (by omega) (by norm_num)
  have p23 : 23 ≤ π 83 := pi_step p22 (by omega) (by norm_num)
  have p24 : 24 ≤ π 89 := pi_step p23 (by omega) (by norm_num)
  have p25 : 25 ≤ π 97 := pi_step p24 (by omega) (by norm_num)
  have p26 : 26 ≤ π 101 := pi_step p25 (by omega) (by norm_num)
  have p27 : 27 ≤ π 103 := pi_step p26 (by omega) (by norm_num)
  have p28 : 28 ≤ π 107 := pi_step p27 (by omega) (by norm_num)
  have p29 : 29 ≤ π 109 := pi_step p28 (by omega) (by norm_num)
  have p30 : 30 ≤ π 113 := pi_step p29 (by omega) (by norm_num)
  have hstep : ∀ {a k : ℕ}, k ≤ π a → a ≤ y → (8 * y + 98) / 35 ≤ k → (8 * y + 98) / 35 ≤ π y :=
    fun hk hay hdiv => hdiv.trans (hk.trans (Nat.monotone_primeCounting hay))
  by_cases h70 : y ≤ 70
  · exact hstep p19 (by omega) (by omega)
  · by_cases h72 : y ≤ 72
    · exact hstep p20 (by omega) (by omega)
    · by_cases h78 : y ≤ 78
      · exact hstep p21 (by omega) (by omega)
      · by_cases h82 : y ≤ 82
        · exact hstep p22 (by omega) (by omega)
        · by_cases h88 : y ≤ 88
          · exact hstep p23 (by omega) (by omega)
          · by_cases h96 : y ≤ 96
            · exact hstep p24 (by omega) (by omega)
            · by_cases h100 : y ≤ 100
              · exact hstep p25 (by omega) (by omega)
              · by_cases h102 : y ≤ 102
                · exact hstep p26 (by omega) (by omega)
                · by_cases h106 : y ≤ 106
                  · exact hstep p27 (by omega) (by omega)
                  · by_cases h108 : y ≤ 108
                    · exact hstep p28 (by omega) (by omega)
                    · by_cases h112 : y ≤ 112
                      · exact hstep p29 (by omega) (by omega)
                      · exact hstep p30 (by omega) (by omega)

end OMA.HardyLittlewoodWheel210H1

open OMA.HardyLittlewoodWheel210H1 in
theorem OMA.solution :
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H1_R1.H1 :=
  ⟨wheel210_linear_bound, linear_le_pi_range⟩
