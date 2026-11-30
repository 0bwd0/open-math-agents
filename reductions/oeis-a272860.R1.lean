import OMAStatements.S_oeis_a272860

namespace OMA.R_oeis_a272860_R1

open OMA.S_oeis_a272860
open scoped Nat.Prime

private theorem counting_envelope {value width : ℕ} (positive : 0 < value)
    (small : value < 2 ^ width) : value ≤ width * (π value + 1) := by
  have hlcm : Nat.lcmUpto value ≤ (2 ^ width) ^ (π value) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun prime _ => (Nat.pow_log_le_self prime positive.ne').trans small.le
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
  calc 2 ^ value ≤ (value + 1) * Nat.lcmUpto value := Chebyshev.two_pow_le_mul_lcmUpto value
    _ ≤ 2 ^ width * (2 ^ width) ^ (π value) := Nat.mul_le_mul (by omega) hlcm
    _ = 2 ^ (width * (π value + 1)) := by rw [pow_mul, pow_succ']

private theorem counting_width {lower upper : ℕ} (ordered : lower ≤ upper) :
    π upper + lower ≤ π lower + upper := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
  change Nat.count Nat.Prime (lower + extra + 1) + lower ≤ Nat.count Nat.Prime (lower + 1) + _
  rw [show lower + extra + 1 = lower + 1 + extra by omega, Nat.count_add]
  have remaining := Nat.count_le (fun index => Nat.Prime (lower + 1 + index)) (n := extra)
  omega

private theorem rank_strict {lower upper : ℕ} (ordered : lower < upper) (prime : upper.Prime) :
    π lower < π upper := by
  exact (Nat.count_monotone Nat.Prime (show lower + 1 ≤ upper by omega)).trans_lt
    (Nat.count_lt_count_succ_iff.2 prime)

private theorem rank_positive {prime : ℕ} (hp : prime.Prime) : 0 < π prime := by
  by_contra! zero
  have := Nat.primeCounting_eq_zero_iff.mp (show π prime = 0 by omega)
  have := hp.two_le
  omega

private theorem collision_size {total first second left right : ℕ}
    (one : D total first second) (two : D total left right) (different : first < left) :
    total < (π left) ^ 2 * left := by
  obtain ⟨_, _, _, sum1, prod1⟩ := one
  obtain ⟨prime, _, _, sum2, prod2⟩ := two
  have strict := rank_strict different prime
  have ranked := Nat.mul_le_mul_right (π right) (show π first + 1 ≤ π left by omega)
  have distance := Nat.mul_le_mul_left (π first) (counting_width (show right ≤ second by omega))
  have balance := congrArg (fun value : ℕ => π first * value) (sum1.trans sum2.symm)
  change π first * (first + second) = π first * (left + right) at balance
  have budget : π right ≤ π first * left := by nlinarith only [ranked, distance, balance, prod1, prod2, Nat.zero_le (π first * first)]
  have smaller := budget.trans_lt ((Nat.mul_lt_mul_right prime.pos).2 strict)
  have scaled := (Nat.mul_lt_mul_left (rank_positive prime)).2 smaller
  nlinarith only [scaled, prod2]

private theorem dyadic_growth (level : ℕ) (large : 26 ≤ level) :
    80 * (level + 1) ^ 4 ≤ 2 ^ level := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le large
  induction extra with
  | zero => decide
  | succ extra previous =>
    have step : 80 * (26 + extra + 1 + 1) ^ 4 ≤ 2 * (80 * (26 + extra + 1) ^ 4) := by
      ring_nf
      omega
    calc 80 * (26 + (extra + 1) + 1) ^ 4 = 80 * (26 + extra + 1 + 1) ^ 4 := by ring
      _ ≤ 2 * (80 * (26 + extra + 1) ^ 4) := step
      _ ≤ 2 * 2 ^ (26 + extra) := Nat.mul_le_mul_left _ (previous (by omega))
      _ = 2 ^ (26 + (extra + 1)) := by rw [← Nat.add_assoc, pow_succ, mul_comm]

private theorem coarse_bound {total left right : ℕ} (pair : D total left right)
    (short : total < (π left) ^ 2 * left) : total < 2 ^ 26 := by
  obtain ⟨lp, rp, ordered, sum, prod⟩ := pair
  by_contra! large
  let level := Nat.log 2 total
  let width := level + 1
  have pos : total ≠ 0 := by omega
  have levelLarge : 26 ≤ level := (Nat.le_log_iff_pow_le (by decide : 1 < 2) pos).2 large
  have upper : total < 2 ^ width := Nat.lt_pow_succ_log_self (by decide) total
  have lower : 2 ^ level ≤ total := Nat.pow_log_le_self 2 pos
  have er := counting_envelope rp.pos (show right < 2 ^ width by omega)
  have el := counting_envelope lp.pos (show left < 2 ^ width by omega)
  have rankpos := rank_positive rp
  have factor := Nat.mul_le_mul_left width (show 1 ≤ π right by omega)
  have ranks : π left ≤ 4 * width := by
    by_contra! largeRank
    have tooLarge := (Nat.mul_lt_mul_right rankpos).2 largeRank
    nlinarith only [tooLarge, factor, er, ordered, sum, prod]
  have each : left ≤ 5 * width ^ 2 := by
    have bigger := Nat.mul_le_mul_left width (show π left + 1 ≤ 4 * width + 1 by omega)
    have atLeast : 1 ≤ width := Nat.succ_pos _
    have square := Nat.mul_le_mul_left width atLeast
    nlinarith only [el, bigger, square]
  have limit : (π left) ^ 2 * left ≤ (4 * width) ^ 2 * (5 * width ^ 2) := by gcongr
  have growth := dyadic_growth level levelLarge
  change 80 * width ^ 4 ≤ 2 ^ level at growth
  nlinarith only [short, limit, growth, lower]

private theorem rank_cut {value rank cutoff : ℕ} (small : π value ≤ rank)
    (table : rank < π cutoff) : value < cutoff := by
  by_contra! ordered
  have := Nat.monotone_primeCounting ordered
  omega

private theorem sharpen {total left right width : ℕ} (pair : D total left right)
    (upper : right < 2 ^ width) (room : left + width < π right) : π left ≤ width := by
  have estimate := counting_envelope pair.2.1.pos upper
  by_contra! large
  have scaled := Nat.mul_le_mul_right (π right) (show width + 1 ≤ π left by omega)
  obtain ⟨_, _, _, sum, prod⟩ := pair
  nlinarith only [scaled, estimate, room, sum, prod]

set_option maxRecDepth 4096 in
private theorem collision_small {total left right : ℕ} (pair : D total left right)
    (short : total < (π left) ^ 2 * left) : total < 16384 := by
  have coarse := coarse_bound pair short
  have ⟨_, rp, ordered, sum, prod⟩ := pair
  by_contra! lower
  have qr : right < 2 ^ 26 := by omega
  have estimate := counting_envelope rp.pos qr
  have many : 300 ≤ π right := by nlinarith only [lower, ordered, sum, estimate]
  have first : π left ≤ 52 := by
    by_contra! excessive
    have extend := Nat.mul_le_mul_right (π right) (show 53 ≤ π left by omega)
    nlinarith only [extend, sum, prod, ordered, estimate, many]
  have small241 := rank_cut first (show 52 < π 241 by decide)
  have second := sharpen pair qr (by omega)
  have small103 := rank_cut second (show 26 < π 103 by decide)
  have cap17 : total < 2 ^ 17 := by
    have bound : (π left) ^ 2 * left ≤ 26 ^ 2 * 103 := by gcongr
    omega
  have third := sharpen pair (show right < 2 ^ 17 by omega) (by omega)
  have small61 := rank_cut third (show 17 < π 61 by decide)
  have cap15 : total < 2 ^ 15 := by
    have bound : (π left) ^ 2 * left ≤ 17 ^ 2 * 61 := by gcongr
    omega
  have fourth := sharpen pair (show right < 2 ^ 15 by omega) (by omega)
  have small53 := rank_cut fourth (show 15 < π 53 by decide)
  have bound : (π left) ^ 2 * left ≤ 15 ^ 2 * 53 := by gcongr
  omega

theorem unique_large {total first second left right : ℕ} (large : 16384 ≤ total)
    (one : D total first second) (two : D total left right) : first = left ∧ second = right := by
  have eqFirst : first = left := by
    rcases lt_trichotomy first left with lt | eq | gt
    · exact False.elim ((collision_small two (collision_size one two lt)).not_ge large)
    · exact eq
    · exact False.elim ((collision_small one (collision_size two one gt)).not_ge large)
  have sum1 := one.2.2.2.1
  have sum2 := two.2.2.2.1
  exact ⟨eqFirst, by omega⟩

def H1 : Prop := ∀ bound : ℕ, ∃ total left right : ℕ, bound < total ∧ D total left right

def H2 : Prop := ∀ total first second left right : ℕ, total < 16384 →
  D total first second → D total left right → first = left

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272860.main := by
  intro abundant finiteCheck
  constructor
  · intro finite
    obtain ⟨limit, bounded⟩ := finite.bddAbove
    obtain ⟨total, left, right, beyond, pair⟩ := abundant limit
    exact beyond.not_ge (bounded (show total ∈ {value : ℕ | ∃ p q : ℕ, D value p q} from ⟨left, right, pair⟩))
  · intro total first second left right one two
    by_cases small : total < 16384
    swap
    · exact unique_large (by omega) one two
    have eqFirst := finiteCheck _ _ _ _ _ small one two
    have sum1 := one.2.2.2.1
    have sum2 := two.2.2.2.1
    exact ⟨eqFirst, by omega⟩

end OMA.R_oeis_a272860_R1
