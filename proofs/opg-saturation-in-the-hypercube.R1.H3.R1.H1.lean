import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1

/-!
Passage des bornes naturelles dyadiques a la convergence reelle.
Credit : @bouchetcyril-commits. Reduction de @Oceanswave, PR137414.
La borne de Cauchy H2 et les valeurs de saturation ne sont pas prouvees ici.
La preuve repose sur le critere de Cauchy et la completude de R dans Mathlib.
Contexte : Morrison, Noel et Scott, question de convergence dans
https://www.openproblemgarden.org/op/saturation_in_the_hypercube .
-/

open Filter
open scoped Topology

namespace DyadicCauchy

lemma cast_nat_dist (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem exists_limit (a : ℕ → ℕ)
    (hb : ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ i j : ℕ, D ≤ i → i ≤ j →
      k * Nat.dist (2 ^ (j - i) * a i) (a j) ≤ 2 ^ j) :
    ∃ L : ℝ, Tendsto (fun d : ℕ => (a d : ℝ) / 2 ^ d) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hkpos : (0 : ℝ) < k := lt_trans (div_pos (by norm_num) hε) hk
  have hkone : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast ne_of_gt hkpos)
  have hke : 1 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
  obtain ⟨D, hD⟩ := hb k hkone
  refine ⟨D, ?_⟩
  intro n hn
  have hcast : (k : ℝ) * (Nat.dist (2 ^ (n - D) * a D) (a n) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast hD D n le_rfl hn
  rw [cast_nat_dist] at hcast
  push_cast at hcast
  have hpn : (0 : ℝ) < 2 ^ n := pow_pos (by norm_num) _
  have hpD : (0 : ℝ) < 2 ^ D := pow_pos (by norm_num) _
  have hpow : (2 : ℝ) ^ (n - D) * 2 ^ D = 2 ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hn]
  have hscale : (a D : ℝ) / 2 ^ D = ((2 : ℝ) ^ (n - D) * a D) / 2 ^ n := by
    apply (div_eq_div_iff hpD.ne' hpn.ne').mpr
    rw [← hpow]
    ring
  have heq : dist ((a n : ℝ) / 2 ^ n) ((a D : ℝ) / 2 ^ D) =
      |(2 : ℝ) ^ (n - D) * a D - a n| / 2 ^ n := by
    rw [Real.dist_eq, abs_sub_comm, hscale, ← sub_div, abs_div, abs_of_pos hpn]
  have hsmall : (k : ℝ) * dist ((a n : ℝ) / 2 ^ n) ((a D : ℝ) / 2 ^ D) ≤ 1 := by
    rw [heq, ← mul_div_assoc]
    exact (div_le_iff₀ hpn).mpr (by simpa using hcast)
  change dist ((a n : ℝ) / 2 ^ n) ((a D : ℝ) / 2 ^ D) < ε
  exact (mul_lt_mul_iff_right₀ hkpos).mp (hsmall.trans_lt hke)

end DyadicCauchy


theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro h hseed m hm
  exact DyadicCauchy.exists_limit
    (fun d => OMA.S_opg_saturation_in_the_hypercube.sat
      (OMA.S_opg_saturation_in_the_hypercube.hypercube d)
      (OMA.S_opg_saturation_in_the_hypercube.hypercube m))
    (fun k hk => h hseed m k hm hk)
