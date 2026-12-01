import OMAStatements.S_mo_331764

/-!
# Proof of MathOverflow 331764: Energy stability of the minmod-limited advection scheme
-/

namespace OMA.S_mo_331764

open scoped BigOperators

private lemma minmod_mul_sub_left_nonneg (x y : ℝ) :
    0 ≤ minmod x y * (x - minmod x y) := by
  unfold minmod
  split_ifs with h1 h2
  · have hmin : min x y ≤ x := min_le_left x y
    have h0 : 0 ≤ min x y := le_min h1.1 h1.2
    nlinarith
  · have hmax : x ≤ max x y := le_max_left x y
    have h0 : max x y ≤ 0 := max_le h2.1 h2.2
    nlinarith
  · simp

private lemma minmod_mul_sub_right_nonneg (x y : ℝ) :
    0 ≤ minmod x y * (y - minmod x y) := by
  unfold minmod
  split_ifs with h1 h2
  · have hmin : min x y ≤ y := min_le_right x y
    have h0 : 0 ≤ min x y := le_min h1.1 h1.2
    nlinarith
  · have hmax : y ≤ max x y := le_max_right x y
    have h0 : max x y ≤ 0 := max_le h2.1 h2.2
    nlinarith
  · simp

private lemma local_energy_le {n : ℕ} (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (u : ZMod (n + 1) → ℝ) (i : ZMod (n + 1)) :
    (step c u i) ^ 2 ≤
      c * (u (i - 1)) ^ 2 + (1 - c) * (u i) ^ 2 +
        c * (1 - c) * (u (i - 1) * slope u (i - 1) - u i * slope u i) := by
  set a : ℝ := u (i - 1)
  set b : ℝ := u i
  set Δ : ℝ := jump u i
  set s₀ : ℝ := slope u (i - 1)
  set s₁ : ℝ := slope u i
  set α : ℝ := c * (1 - c) / 2
  have hs₀ : 0 ≤ s₀ * (Δ - s₀) := by
    have hs₀_def : s₀ = minmod (jump u (i - 1)) Δ := by
      simp [s₀, slope, Δ, sub_add_cancel]
    rw [hs₀_def]
    exact minmod_mul_sub_right_nonneg (jump u (i - 1)) Δ
  have hs₁ : 0 ≤ s₁ * (Δ - s₁) := by
    have hs₁_def : s₁ = minmod Δ (jump u (i + 1)) := rfl
    rw [hs₁_def]
    exact minmod_mul_sub_left_nonneg Δ (jump u (i + 1))
  have hid :
      c * a ^ 2 + (1 - c) * b ^ 2 + c * (1 - c) * (a * s₀ - b * s₁) - (step c u i) ^ 2 =
        α * (2 * (1 - c) * (s₀ * (Δ - s₀)) + 2 * c * (s₁ * (Δ - s₁)) +
          α * ((Δ - s₀) + (Δ - s₁)) ^ 2 + (1 - c) * (2 - c) * (Δ - s₀) ^ 2 +
          c * (1 + c) * (Δ - s₁) ^ 2) := by
    simp only [step, α, Δ, jump, a, b, s₀, s₁]
    ring
  have hα : 0 ≤ α := by positivity
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have h2c : 0 ≤ 2 - c := by linarith
  have h1pc : 0 ≤ 1 + c := by linarith
  have hnonneg : 0 ≤
      α * (2 * (1 - c) * (s₀ * (Δ - s₀)) + 2 * c * (s₁ * (Δ - s₁)) +
        α * ((Δ - s₀) + (Δ - s₁)) ^ 2 + (1 - c) * (2 - c) * (Δ - s₀) ^ 2 +
        c * (1 + c) * (Δ - s₁) ^ 2) := by
    positivity
  linarith

end OMA.S_mo_331764

theorem OMA.solution : type_of% @OMA.S_mo_331764.main := by
  intro n c hc0 hc1 u
  have hsum :
      (∑ i : ZMod (n + 1), (OMA.S_mo_331764.step c u i) ^ 2) ≤
        ∑ i : ZMod (n + 1),
          (c * (u (i - 1)) ^ 2 + (1 - c) * (u i) ^ 2 +
            c * (1 - c) *
              (u (i - 1) * OMA.S_mo_331764.slope u (i - 1) -
                u i * OMA.S_mo_331764.slope u i)) :=
    Finset.sum_le_sum fun i _ => OMA.S_mo_331764.local_energy_le c hc0 hc1 u i
  have hshift1 :
      (∑ i : ZMod (n + 1), (u (i - 1)) ^ 2) = ∑ i : ZMod (n + 1), (u i) ^ 2 :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod (n + 1))) (fun x => (u x) ^ 2)
  have hshift2 :
      (∑ i : ZMod (n + 1), u (i - 1) * OMA.S_mo_331764.slope u (i - 1)) =
        ∑ i : ZMod (n + 1), u i * OMA.S_mo_331764.slope u i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod (n + 1)))
      (fun x => u x * OMA.S_mo_331764.slope u x)
  have hsimp :
      (∑ i : ZMod (n + 1),
          (c * (u (i - 1)) ^ 2 + (1 - c) * (u i) ^ 2 +
            c * (1 - c) *
              (u (i - 1) * OMA.S_mo_331764.slope u (i - 1) -
                u i * OMA.S_mo_331764.slope u i))) =
        ∑ i : ZMod (n + 1), (u i) ^ 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hshift1, hshift2, sub_self, mul_zero, add_zero]
    ring
  exact hsum.trans_eq hsimp
