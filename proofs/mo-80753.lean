import OMAStatements.S_mo_80753
import Mathlib

namespace W296
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma two_norm : (p:ℝ)⁻¹ ^ 3 < ‖(2:ℤ_[p])‖ ^ 2 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  by_cases h : p = 2
  · subst h
    have : ‖(2:ℤ_[2])‖ = 2⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
    rw [this]; norm_num
  · have h2 : ¬ ‖((2:ℤ):ℤ_[p])‖ < 1 := by
      rw [PadicInt.norm_int_lt_one_iff_dvd]
      intro hd
      have : p ∣ 2 := by exact_mod_cast hd
      exact h ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
    have h1 : ‖((2:ℤ):ℤ_[p])‖ = 1 := le_antisymm (PadicInt.norm_le_one _) (not_lt.1 h2)
    have : ‖(2:ℤ_[p])‖ = 1 := by simpa using h1
    rw [this]
    have h0 : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have h00 : 0 ≤ (p:ℝ)⁻¹ := by positivity
    calc (p:ℝ)⁻¹ ^ 3 < 1 ^ 3 := by gcongr
      _ = 1 ^ 2 := by norm_num

lemma sq_exists (x : ℤ_[p]) : ∃ z : ℤ_[p], z ^ 2 = 1 + (p:ℤ_[p])^3 * x^4 := by
  set c : ℤ_[p] := 1 + (p:ℤ_[p])^3 * x^4 with hc
  have hn : ‖(X^2 - C c : ℤ_[p][X]).aeval (1:ℤ_[p])‖ <
      ‖(Polynomial.derivative (X^2 - C c : ℤ_[p][X])).aeval (1:ℤ_[p])‖ ^ 2 := by
    have e1 : (X^2 - C c : ℤ_[p][X]).aeval (1:ℤ_[p]) = -((p:ℤ_[p])^3 * x^4) := by
      simp [hc]
    have e2 : (Polynomial.derivative (X^2 - C c : ℤ_[p][X])).aeval (1:ℤ_[p]) = 2 := by
      simp; norm_num
    rw [e1, e2, norm_neg, norm_mul, norm_pow, norm_pow, PadicInt.norm_p]
    have hx : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
    have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
    calc (p:ℝ)⁻¹ ^ 3 * ‖x‖ ^ 4 ≤ (p:ℝ)⁻¹ ^ 3 * 1 := by
          gcongr
          exact pow_le_one₀ hx0 hx
      _ < _ := by rw [mul_one]; exact two_norm
  obtain ⟨z, hz, -⟩ := hensels_lemma hn
  refine ⟨z, ?_⟩
  simp at hz
  linear_combination hz

lemma norm_le_one_of_sq (x y : ℚ_[p]) (h : y^2 = 1 + (p:ℚ_[p])^3 * x^4) : ‖x‖ ≤ 1 := by
  by_contra hx
  push Not at hx
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  have hP : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hP1 : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  set a := -x.valuation
  have hxn : ‖x‖ = (p:ℝ)^a := Padic.norm_eq_zpow_neg_valuation hx0
  have ha : 1 ≤ a := by
    by_contra ha
    push Not at ha
    have : (p:ℝ)^a ≤ (p:ℝ)^(0:ℤ) := zpow_le_zpow_right₀ hP1.le (by omega)
    rw [hxn] at hx; simp at this; linarith
  have ht : ‖(p:ℚ_[p])^3 * x^4‖ = (p:ℝ)^(4*a - 3) := by
    rw [norm_mul, norm_pow, norm_pow, Padic.norm_p, hxn, zpow_sub₀ hP.ne', mul_comm (4:ℤ) a,
      zpow_mul, div_eq_mul_inv, mul_comm, inv_pow]
    norm_cast
  have hbig : ‖(1:ℚ_[p])‖ < ‖(p:ℚ_[p])^3 * x^4‖ := by
    rw [ht, norm_one]
    have : (p:ℝ)^(0:ℤ) < (p:ℝ)^(4*a-3) := zpow_lt_zpow_right₀ hP1 (by omega)
    simpa using this
  have hsum : ‖(1:ℚ_[p]) + (p:ℚ_[p])^3 * x^4‖ = ‖(p:ℚ_[p])^3 * x^4‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hbig.ne]
    exact max_eq_right hbig.le
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h3 : (p:ℚ_[p])^3 * x^4 = -1 := by linear_combination -h
    rw [h3] at hbig
    simp at hbig
  set b := -y.valuation
  have hyn : ‖y‖ = (p:ℝ)^b := Padic.norm_eq_zpow_neg_valuation hy0
  have := congrArg norm h
  rw [hsum, ht, norm_pow, hyn, ← zpow_natCast, ← zpow_mul] at this
  have := zpow_right_injective₀ hP hP1.ne' this
  omega

lemma map_norm_le_one (σ : ℚ_[p] ≃+* ℚ_[p]) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ‖σ x‖ ≤ 1 := by
  obtain ⟨xi, hxi⟩ : ∃ xi : ℤ_[p], (xi : ℚ_[p]) = x := ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨z, hz⟩ := sq_exists xi
  have hz' : ((z : ℚ_[p]))^2 = 1 + (p:ℚ_[p])^3 * x^4 := by
    have := congrArg (PadicInt.Coe.ringHom (p := p)) hz
    rw [map_pow, map_add, map_mul, map_pow, map_pow, map_one, map_natCast] at this
    rw [← hxi]
    exact this
  apply norm_le_one_of_sq (σ x) (σ (z:ℚ_[p]))
  rw [← map_pow, hz', map_add, map_mul, map_pow, map_pow, map_natCast, map_one]

lemma map_norm_le (σ : ℚ_[p] ≃+* ℚ_[p]) (x : ℚ_[p]) : ‖σ x‖ ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hP : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  set v := x.valuation
  have hxn : ‖x‖ = (p:ℝ)^(-v) := Padic.norm_eq_zpow_neg_valuation hx
  have h1 : ‖x * (p:ℚ_[p])^(-v)‖ ≤ 1 := by
    rw [norm_mul, norm_zpow, Padic.norm_p, hxn, inv_zpow', ← zpow_add₀ hP.ne']
    simp
  have h2 := map_norm_le_one σ _ h1
  rw [map_mul, map_zpow₀, map_natCast, norm_mul, norm_zpow, Padic.norm_p, inv_zpow', neg_neg] at h2
  rw [hxn]
  have hpos : 0 < (p:ℝ)^v := zpow_pos hP _
  calc ‖σ x‖ = ‖σ x‖ * (p:ℝ)^v * (p:ℝ)^(-v) := by
        rw [mul_assoc, ← zpow_add₀ hP.ne']; simp
    _ ≤ 1 * (p:ℝ)^(-v) := by gcongr
    _ = (p:ℝ)^(-v) := one_mul _

theorem padic_aut (σ : ℚ_[p] ≃+* ℚ_[p]) (x : ℚ_[p]) : σ x = x := by
  have hc : Continuous σ := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
    exact map_norm_le σ _
  have := (Padic.denseRange_ratCast p).equalizer hc continuous_id (funext fun q => by simp [map_ratCast])
  exact congrFun this x

end W296

theorem OMA.solution : type_of% @OMA.S_mo_80753.main := by
  refine ⟨fun σ x => ?_, fun p _ σ x => W296.padic_aut σ x⟩
  have := Subsingleton.elim (σ : ℝ →+* ℝ) (RingHom.id ℝ)
  exact RingHom.congr_fun this x

