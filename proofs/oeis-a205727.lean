import OMAStatements.S_oeis_a205727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a205727.main := by
  intro G j
  let n := j.natAbs
  have hsq : (n : ℤ) ^ 2 = j ^ 2 := by simp [n, sq_abs]
  constructor
  · rintro ⟨k, p, q, hp, hq, ⟨t, ht⟩, he⟩
    have h4 : 4 ≤ p*q := Nat.mul_le_mul hp.two_le hq.two_le
    have h5 : 5 ≤ p*q := by omega
    have h5z : (5 : ℤ) ≤ (p : ℤ)*q := by exact_mod_cast h5
    change 3 ≤ n
    by_contra! hn
    have hz : (n : ℤ) ≤ 2 := by omega
    nlinarith [sq_nonneg k, mul_nonneg (show 0 ≤ (2 : ℤ) - n by omega) (show 0 ≤ (2 : ℤ) + n by positivity)]
  · intro hn
    change 3 ≤ n at hn
    obtain ⟨p,q,hp,hq,hs⟩ := G (2*n) (by omega) ⟨n, by omega⟩
    have hop : p % 2 = 1 := by rcases hp.eq_two_or_odd with hp' | hp' <;> rcases hq.eq_two_or_odd with hq' | hq' <;> omega
    have hoq : q % 2 = 1 := by omega
    have hs' : (2 : ℤ)*n = (p : ℤ)+q := by exact_mod_cast hs
    refine ⟨(p : ℤ) - n, p, q, hp, hq, (hp.odd_of_ne_two (by omega)).mul (hq.odd_of_ne_two (by omega)), ?_⟩
    rw [← hsq, show (q : ℤ) = 2*n-p by linarith]
    ring
