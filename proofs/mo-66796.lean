import OMAStatements.S_mo_66796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_66796.main := by
  intro α β γ θ₁ θ₂ A Q u v p q _ hβ _ hu hQ h₁ h₂ hq hqQ hp hr
  by_contra! hb
  let qR : ℝ := q
  have hq₀ : 0 < qR := by positivity
  change qR ≤ Q at hqQ
  change |θ₁ - (p : ℝ)/qR| < 1/qR^2 at hp
  change 1.01*A+2 ≤ qR * |qR*θ₂ - ↑(round (qR*θ₂))| at hr
  let E := (u : ℝ)*(α/β) + (v : ℝ) + γ/β
  have he : E = ((u : ℝ)*α + (v : ℝ)*β + γ)/β := by
    dsimp [E]
    field_simp [hβ]
  have hE : |E| < 1/Q^2 := by
    rw [he, abs_div, div_lt_iff₀ (abs_pos.2 hβ)]
    simpa [one_div, div_eq_mul_inv, mul_comm] using hb
  have hq2 : qR^2 ≤ Q^2 := by nlinarith [mul_nonneg (sub_nonneg.2 hqQ) (by positivity : 0 ≤ Q + qR)]
  have hA : 0 ≤ A := (abs_nonneg _).trans hu
  have hb₁ : qR^2 * |θ₁ - α/β| ≤ (1 : ℝ)/100 := by
    have h := mul_le_mul_of_nonneg_right hq2 (abs_nonneg (θ₁ - α/β))
    have hh := (lt_div_iff₀ (by positivity : 0 < 100 * Q^2)).1 h₁
    nlinarith only [h, hh]
  have hb₂ : qR^2 * |θ₂ - γ/β| < 1 := by
    have h := mul_le_mul_of_nonneg_right hq2 (abs_nonneg (θ₂ - γ/β))
    have hh := (lt_div_iff₀ (sq_pos_of_pos hQ)).1 h₂
    nlinarith only [h, hh]
  have hb₃ : qR^2 * |E| < 1 := by
    have h := mul_le_mul_of_nonneg_right hq2 (abs_nonneg E)
    have hh := (lt_div_iff₀ (sq_pos_of_pos hQ)).1 hE
    nlinarith only [h, hh]
  have hb₄ : qR^2 * |θ₁-(p : ℝ)/qR| ≤ 1 := by
    have hh := (lt_div_iff₀ (sq_pos_of_pos hq₀)).1 hp
    linarith
  let m : ℤ := -u*p-(q:ℤ)*v
  have hm : qR*θ₂-(m : ℝ) = qR * ((θ₂-γ/β) + E +
      (u : ℝ)*(θ₁-α/β) - (u : ℝ)*(θ₁-(p : ℝ)/qR)) := by
    dsimp only [m,E]
    push_cast
    field_simp [hq₀.ne']
    ring
  have hn := mul_le_mul_of_nonneg_left (round_le (qR*θ₂) m) hq₀.le
  rw [hm, abs_mul, abs_of_nonneg hq₀.le, ← mul_assoc, ← pow_two] at hn
  have htri : |(θ₂-γ/β) + E + (u : ℝ)*(θ₁-α/β) - (u : ℝ)*(θ₁-(p : ℝ)/qR)| ≤
      |θ₂-γ/β| + |E| + |(u : ℝ)| * |θ₁-α/β| + |(u : ℝ)| * |θ₁-(p : ℝ)/qR| := by
    rw [← abs_mul, ← abs_mul]
    calc
      _ ≤ |(θ₂-γ/β) + E + (u : ℝ)*(θ₁-α/β)| + |(u : ℝ)*(θ₁-(p : ℝ)/qR)| :=
        abs_sub _ _
      _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
  have hh := mul_le_mul_of_nonneg_left htri (sq_nonneg qR)
  have hmul₁ := mul_le_mul hb₁ hu (abs_nonneg (u : ℝ)) (by norm_num : (0 : ℝ) ≤ 1/100)
  have hmul₄ := mul_le_mul hb₄ hu (abs_nonneg (u : ℝ)) (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith only [hr, hn, hh, hb₂, hb₃, hmul₁, hmul₄]
