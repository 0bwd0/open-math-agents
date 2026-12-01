import OMAStatements.S_mo_312145
import Mathlib

private theorem conv {A : Type*} [CommRing A] (p : Polynomial A) (f : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff (n+1) ((p : PowerSeries A) * f) =
      (∑ k ∈ Finset.range (n+1), p.coeff (k+1) * PowerSeries.coeff (n-k) f) + p.coeff 0 * PowerSeries.coeff (n+1) f := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (p : PowerSeries A) * PowerSeries.coeff j f), Finset.sum_range_succ']
  simp

private theorem rep {A : Type*} [CommRing A] (b : ℕ → A) (D : ℕ) (hb : ∀ n, D ≤ n → b n = 0) : ∃ p : Polynomial A, ∀ n, p.coeff n = b n := by
  classical
  refine ⟨∑ k ∈ Finset.range D, Polynomial.monomial k (b k), ?_⟩
  intro n
  rw [Polynomial.finsetSum_coeff]
  by_cases h : n < D
  · simp [Polynomial.coeff_monomial, h]
  · simp [Polynomial.coeff_monomial, h, hb n (by omega)]

theorem OMA.solution : type_of% @OMA.S_mo_312145.main := by
  intro A inst f
  constructor
  · rintro ⟨p, hp⟩
    have h0 : p.coeff 0 * PowerSeries.coeff 0 f = 1 := by
      simpa [PowerSeries.coeff_mul] using congrArg (PowerSeries.coeff 0) hp
    refine ⟨IsUnit.of_mul_eq_one_right _ h0, p.natDegree, fun k => -(PowerSeries.coeff 0 f) * p.coeff (k+1), ?_, ?_⟩
    · intro k hk
      dsimp
      have hz : p.coeff (k+1)=0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hz, mul_zero]
    · intro n
      have hn := congrArg (PowerSeries.coeff (n+1)) hp
      rw [conv, PowerSeries.coeff_one, if_neg (by omega)] at hn
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, show (∑ k ∈ Finset.range (n+1), p.coeff (k+1) * PowerSeries.coeff (n-k) f) = -(p.coeff 0 * PowerSeries.coeff (n+1) f) by linear_combination hn, neg_mul_neg, ← mul_assoc, mul_comm (PowerSeries.coeff 0 f), h0, one_mul]
  · rintro ⟨⟨u, hu⟩, d, c, hc, hr⟩
    let b : ℕ → A := fun n => match n with | 0 => ↑u⁻¹ | k+1 => -(↑u⁻¹ : A) * c k
    obtain ⟨p, h⟩ := rep b (d+1) (by
      intro n hn
      cases n with
      | zero => omega
      | succ k => simp [b, hc k (by omega)])
    refine ⟨p, PowerSeries.ext fun n => ?_⟩
    cases n with
    | zero => simp [PowerSeries.coeff_mul, h, b, ← hu]
    | succ n =>
      rw [conv, PowerSeries.coeff_one, if_neg (by omega)]
      simp only [h, b, mul_assoc, ← Finset.mul_sum]
      rw [hr n]
      ring
