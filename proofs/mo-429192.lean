import OMAStatements.S_mo_429192
import Mathlib

namespace OMA.W255A
open OMA.S_mo_429192

lemma hsum (s : ℂ) (hs : 1 < s.re) : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
  have := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.2 hs)
  simpa using this

lemma pw (s : ℂ) (n : ℕ) : ((n : ℂ) + 1) ^ (s - 1) = ((n : ℂ) + 1) ^ s / ((n : ℂ) + 1) := by
  have h1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  rw [Complex.cpow_sub _ _ h1, Complex.cpow_one]

lemma cne (s : ℂ) (n : ℕ) : ((n : ℂ) + 1) ^ s ≠ 0 := by
  have h1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  rw [Ne, Complex.cpow_eq_zero_iff]; tauto

lemma key (s : ℂ) (n : ℕ) : 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1)) +
    1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s + 1 - 1)) = 1 / ((n : ℂ) + 1) ^ s := by
  have h1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
  have h2 : ((n : ℂ) + 2) ≠ 0 := by norm_cast
  have hc := cne s n
  rw [pw, add_sub_cancel_right]
  field_simp
  ring

lemma gsum (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s + 1 - 1))) := by
  refine Summable.of_norm_bounded (hsum s hs).norm ?_
  intro n
  rw [add_sub_cancel_right, norm_div, norm_div, norm_one, norm_mul]
  have hc : 0 < ‖((n : ℂ) + 1) ^ s‖ := norm_pos_iff.2 (cne s n)
  have : (1 : ℝ) ≤ ‖((n : ℂ) + 2)‖ := by
    have : ((n : ℂ) + 2) = ((n + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; norm_cast; omega
  exact one_div_le_one_div_of_le hc (le_mul_of_one_le_left hc.le this)

lemma part1 (s : ℂ) (hs : 1 < s.re) : riemannZeta s = F s + F (s + 1) := by
  have hg := gsum s hs
  have hf : Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1))) := by
    have := (hsum s hs).sub hg
    refine this.congr ?_
    intro n; rw [← key s n]; ring
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, F, F, ← hf.tsum_add hg]
  exact tsum_congr (fun n => (key s n).symm)


lemma fsum (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1))) := by
  have := (hsum s hs).sub (gsum s hs)
  refine this.congr ?_
  intro n; rw [← key s n]; ring

lemma F2 : F ((2 : ℕ) : ℂ) = 1 := by
  have hS := fsum 2 (by norm_num)
  have ht : ∀ n : ℕ, 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ ((2 : ℂ) - 1)) =
      1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 1 + 1) := by
    intro n
    have h1 : ((n : ℂ) + 1) ≠ 0 := by norm_cast
    have h2 : ((n : ℂ) + 2) ≠ 0 := by norm_cast
    have h3 : ((n : ℂ) + 1 + 1) ≠ 0 := by norm_cast
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
    field_simp; ring
  have hp : ∀ N : ℕ, ∑ n ∈ Finset.range N,
      1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ ((2 : ℂ) - 1)) = 1 - 1 / ((N : ℂ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, ht]; push_cast; ring
  have hh : HasSum (fun n : ℕ => 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ ((2 : ℂ) - 1))) 1 := by
    rw [hS.hasSum_iff_tendsto_nat]
    simp only [hp]
    have := (tendsto_const_nhds (x := (1 : ℂ))).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    simpa using this
  rw [F]; push_cast; exact hh.tsum_eq

lemma part2 (m : ℕ) : F ((m + 2 : ℕ) : ℂ) = (-1) ^ (m + 2) +
      ∑ k ∈ Finset.Ico 2 (m + 2), (-1) ^ (m + 2 + k + 1) * riemannZeta k := by
  induction m with
  | zero => rw [F2]; simp
  | succ m ih =>
    have h := part1 ((m + 2 : ℕ) : ℂ) (by simp; linarith)
    have e : ((m + 1 + 2 : ℕ) : ℂ) = ((m + 2 : ℕ) : ℂ) + 1 := by push_cast; ring
    rw [e, eq_sub_of_add_eq' h.symm, ih, Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 2)]
    rw [show m + 1 + 2 = m + 2 + 1 by ring]
    have : ∀ k, ((-1 : ℂ)) ^ (m + 2 + 1 + k + 1) = - (-1) ^ (m + 2 + k + 1) := by
      intro k; rw [show m + 2 + 1 + k + 1 = (m + 2 + k + 1) + 1 by ring, pow_succ]; ring
    have h2 : ((-1 : ℂ)) ^ (m + 2 + 1 + (m + 2) + 1) = 1 := by
      rw [show m + 2 + 1 + (m + 2) + 1 = 2 * (m + 3) by ring, pow_mul]; norm_num
    rw [h2]
    simp only [this, neg_mul, Finset.sum_neg_distrib]
    rw [pow_succ (-1 : ℂ) (m + 2)]
    ring

end OMA.W255A

theorem OMA.solution : type_of% @OMA.S_mo_429192.main := by
  refine ⟨OMA.W255A.part1, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact OMA.W255A.part2 m

