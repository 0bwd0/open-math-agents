import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1
import Mathlib

/-!
Step opg-saturation-in-the-hypercube.R1.H3.R1.H1: hypothesis H1 of reduction
opg-saturation-in-the-hypercube.R1.H3.R1.

The hypothesis says that, for every `k ≥ 1`, eventually
`k · |2^(d₂ - d₁) s(d₁) - s(d₂)| ≤ 2^d₂` for `d₁ ≤ d₂`, where `s(d) = sat(Q_d, Q_m)`. Dividing by
`2^d₂`, the sequence `a(d) = s(d) / 2^d` satisfies `|a(d₂) - a(d₁)| ≤ 1/k` eventually: it is a Cauchy
sequence of reals, so it converges.
-/

namespace OMA.SaturationR1H3R1H1Proof

open Filter Topology

/-- The distance of natural numbers, as a real number. -/
theorem dist_cast (x y : ℕ) : (Nat.dist x y : ℝ) = |(y : ℝ) - x| := by
  rcases le_total x y with h | h
  · have h' : (x : ℝ) ≤ y := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonneg (by linarith)]
  · have h' : (y : ℝ) ≤ x := by exact_mod_cast h
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (by linarith)]
    ring

/-- A real sequence `a d = s d / 2^d` with the eventual bound `k · |2^(d₂-d₁) s d₁ - s d₂| ≤ 2^d₂`
for every `k ≥ 1` converges. -/
theorem converges (s : ℕ → ℕ)
    (h : ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d₁ d₂ : ℕ, D ≤ d₁ → d₁ ≤ d₂ →
      k * Nat.dist (2 ^ (d₂ - d₁) * s d₁) (s d₂) ≤ 2 ^ d₂) :
    ∃ L : ℝ, Tendsto (fun d : ℕ => (s d : ℝ) / 2 ^ d) atTop (𝓝 L) := by
  set a : ℕ → ℝ := fun d => (s d : ℝ) / 2 ^ d with ha
  -- the basic estimate
  have est : ∀ k : ℕ, 1 ≤ k → ∃ D : ℕ, ∀ d₁ d₂ : ℕ, D ≤ d₁ → d₁ ≤ d₂ →
      (k : ℝ) * |a d₂ - a d₁| ≤ 1 := by
    intro k hk
    obtain ⟨D, hD⟩ := h k hk
    refine ⟨D, fun d₁ d₂ h1 h12 => ?_⟩
    have hb := hD d₁ d₂ h1 h12
    have hpow : (2 : ℝ) ^ d₂ = 2 ^ (d₂ - d₁) * 2 ^ d₁ := by
      rw [← pow_add, Nat.sub_add_cancel h12]
    have hpos2 : (0 : ℝ) < 2 ^ d₂ := by positivity
    have hpos1 : (0 : ℝ) < 2 ^ d₁ := by positivity
    -- `a d₂ - a d₁ = (s d₂ - 2^(d₂-d₁) s d₁) / 2^d₂`
    have hdiff : a d₂ - a d₁ = ((s d₂ : ℝ) - 2 ^ (d₂ - d₁) * s d₁) / 2 ^ d₂ := by
      simp only [ha]
      rw [hpow]
      field_simp
    have hdist : |(s d₂ : ℝ) - 2 ^ (d₂ - d₁) * s d₁| =
        (Nat.dist (2 ^ (d₂ - d₁) * s d₁) (s d₂) : ℝ) := by
      rw [dist_cast]
      push_cast
      rfl
    rw [hdiff, abs_div, abs_of_pos hpos2, hdist, mul_div_assoc', div_le_one hpos2]
    exact_mod_cast hb
  -- Cauchy
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hk1 : 1 ≤ k := by
      have : 0 < k := by exact_mod_cast hkpos
      omega
    obtain ⟨D, hD⟩ := est k hk1
    refine ⟨D, fun d hd => ?_⟩
    have hb := hD D d le_rfl hd
    rw [Real.dist_eq]
    have h1 : 1 / ε < k := hk
    rw [div_lt_iff₀ hε] at h1
    nlinarith [abs_nonneg (a d - a D)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨L, hL⟩

end OMA.SaturationR1H3R1H1Proof

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro h h11 m hm
  exact OMA.SaturationR1H3R1H1Proof.converges _ (fun k hk => h h11 m k hm hk)
