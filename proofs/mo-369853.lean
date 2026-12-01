import OMAStatements.S_mo_369853
import Mathlib
open Finset Filter OMA.S_mo_369853
private lemma countMult (p x : ℕ) (hp : 0 < p) : ((Icc 1 x).filter (p ∣ ·)).card ≤ x / p := by
  let s := (Icc 1 x).filter (p ∣ ·)
  have H : s.image (· / p) ⊆ Icc 1 (x / p) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨ha,hb⟩ := mem_filter.mp hn
    obtain ⟨hc,hd⟩ := mem_Icc.mp ha
    refine mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hp).mpr ?_, Nat.div_le_div_right hd⟩
    simpa using Nat.le_of_dvd hc hb
  have I : Set.InjOn (· / p) (s : Set ℕ) := by
    intro n hn m hm he
    calc
      n = n / p * p := (Nat.div_mul_cancel (mem_filter.mp hn).2).symm
      _ = m / p * p := congrArg (· * p) he
      _ = m := Nat.div_mul_cancel (mem_filter.mp hm).2
  have := card_le_card H
  simpa [card_image_of_injOn I, Nat.card_Icc, s] using this
private lemma sumBound (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (s : Finset ℕ) : ‖∑ i ∈ s, a i‖ ≤ s.card := by
  calc
    _ ≤ ∑ i ∈ s, ‖a i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, (1 : ℝ) := sum_le_sum fun i _ => ha i
    _ = _ := by simp
 theorem OMA.solution : type_of% @OMA.S_mo_369853.main := by
  constructor
  · intro a ha x Q hx hQ
    unfold avg rate
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply le_trans (sum_le_sum (g := fun _ => (2:ℝ)) ?_) (by simp [mul_comm])
    intro p hp
    have hpos := (mem_Icc.mp (mem_filter.mp hp).1).1
    apply le_trans (norm_sub_le _ _)
    simp only [norm_mul, norm_div, Complex.norm_natCast, norm_one]
    have h1 := sumBound a ha ((Icc 1 x).filter (p ∣ ·))
    have h2 := sumBound a ha (Icc 1 x)
    simp [Nat.card_Icc] at h2
    have h3 := (Nat.le_div_iff_mul_le hpos).mp (countMult p x hpos)
    have h4 : ((((Icc 1 x).filter (p ∣ ·)).card : ℕ) : ℝ) * p ≤ x := by exact_mod_cast h3
    have hx' : 0 < (x:ℝ) := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (p:ℝ) by positivity)]
  · have hN : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
    apply squeeze_zero' (g := fun Q : ℕ => (2 * (Real.log 4 + 1)) / Real.log Q)
    · exact Eventually.of_forall fun Q => by unfold rate; positivity
    · filter_upwards [hN.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)), eventually_ge_atTop (1 : ℕ)] with Q h hQ
      simp only [Nat.floor_natCast] at h
      rw [rate, ← Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_card_eq_primeCounting]
      have hq : 0 < (Q : ℝ) := by exact_mod_cast hQ
      apply (div_le_iff₀ hq).mpr
      linarith [show (2 * (Real.log 4 + 1) / Real.log Q) * Q = 2 * ((Real.log 4 + 1) * Q / Real.log Q) by ring]
    · exact (Real.tendsto_log_atTop.comp hN).const_div_atTop _
