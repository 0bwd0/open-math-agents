import OMAStatements.S_mo_386491
import Mathlib

open OMA.S_mo_386491 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_386491.main := by
  intro a ha K M U hM hU hK
  set c : ℝ := min U a with hc
  have hc0 : 0 < c := lt_min hU ha
  have hre : ∀ u : ℂ, ∀ j : ℕ, (u + (j : ℂ) * (a : ℂ)).re = u.re + j * a := by
    intro u j; simp
  have LA : ∀ u : ℂ, U ≤ u.re → ∀ j : ℕ, c * (j + 1) ≤ ‖u + (j : ℂ) * (a : ℂ)‖ := by
    intro u hu j
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [hre]
    have h1 : c ≤ U := min_le_left _ _
    have h2 : c ≤ a := min_le_right _ _
    have hj : (0:ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  have LB : ∀ u : ℂ, U ≤ u.re → ∀ n : ℕ,
      c ^ n * (n.factorial : ℝ) ≤ ∏ j ∈ Finset.range n, ‖u + (j : ℂ) * (a : ℂ)‖ := by
    intro u hu n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
      push_cast
      have := LA u hu n
      have h0 : 0 ≤ c ^ n * (n.factorial : ℝ) := by positivity
      calc c ^ n * c * ((n + 1) * (n.factorial : ℝ)) = (c ^ n * n.factorial) * (c * (n + 1)) := by ring
        _ ≤ _ := mul_le_mul ih this (by positivity) (le_trans h0 ih)
  have LK : ∀ u : ℂ, U ≤ u.re → ∀ n : ℕ,
      ‖∏ j ∈ Finset.range n, K (u + (j : ℂ) * (a : ℂ))‖ ≤ M ^ n := by
    intro u hu n
    rw [norm_prod]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have hk := hK (u + (n : ℂ) * (a : ℂ)) (by rw [hre]; have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
      exact mul_le_mul ih hk (norm_nonneg _) (pow_nonneg hM _)
  set b : ℕ → ℝ := fun n => (1 / c) * ((M / c) ^ n / (n.factorial : ℝ)) with hb
  have hbs : Summable b := (Real.summable_pow_div_factorial (M / c)).mul_left (1 / c)
  have hterm : ∀ u : ℂ, U ≤ u.re → ∀ n, ‖term K (a : ℂ) u n‖ ≤ b n := by
    intro u hu n
    rw [term, norm_div]
    have hden := LB u hu (n + 1)
    rw [← norm_prod] at hden
    have hpos : 0 < c ^ (n+1) * ((n+1).factorial : ℝ) := by positivity
    rw [div_le_iff₀ (hpos.trans_le hden)]
    refine (LK u hu n).trans ?_
    have hfac : ((n.factorial : ℝ)) ≤ ((n+1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    have e : b n * (c ^ (n+1) * ((n+1).factorial : ℝ)) = M ^ n * (((n+1).factorial : ℝ) / n.factorial) := by
      simp only [hb]
      rw [div_pow]
      field_simp
      ring
    have hge : 1 ≤ ((n+1).factorial : ℝ) / n.factorial := by
      rw [le_div_iff₀ (by positivity)]; simpa using hfac
    calc M ^ n = M ^ n * 1 := by ring
      _ ≤ M ^ n * (((n+1).factorial : ℝ) / n.factorial) :=
          mul_le_mul_of_nonneg_left hge (pow_nonneg hM _)
      _ = b n * (c ^ (n+1) * ((n+1).factorial : ℝ)) := e.symm
      _ ≤ b n * ‖∏ j ∈ Finset.range (n + 1), (u + (j : ℂ) * (a : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hden (by simp only [hb]; positivity)
  have hsum : ∀ u : ℂ, U ≤ u.re → Summable (term K (a : ℂ) u) := fun u hu =>
    Summable.of_norm_bounded hbs (hterm u hu)
  set F : ℂ → ℂ := fun u => ∑' n, term K (a : ℂ) u n with hF
  have hshift : ∀ u : ℂ, U ≤ u.re → ∀ n,
      u * term K (a : ℂ) u (n + 1) = K u * term K (a : ℂ) (u + a) n := by
    intro u hu n
    have hu0 : u ≠ 0 := by
      intro h; rw [h] at hu; simp at hu; linarith
    simp only [term]
    rw [Finset.prod_range_succ' (fun j => K (u + (j : ℂ) * (a : ℂ))),
      Finset.prod_range_succ' (fun j => (u + (j : ℂ) * (a : ℂ)))]
    have e1 : ∀ j : ℕ, u + ((j + 1 : ℕ) : ℂ) * (a : ℂ) = u + (a : ℂ) + (j : ℂ) * (a : ℂ) := by
      intro j; push_cast; ring
    simp only [e1, Nat.cast_zero, zero_mul, add_zero]
    have hd : ∏ j ∈ Finset.range (n + 1), (u + (a:ℂ) + (j : ℂ) * (a : ℂ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ h
      have := LA (u + a) (by simp; linarith) j
      rw [h, norm_zero] at this
      have : 0 < c * (j + 1) := by positivity
      linarith
    field_simp
  have hFE : ∀ u : ℂ, U ≤ u.re → u * F u - 1 = K u * F (u + a) := by
    intro u hu
    have hua : U ≤ (u + a).re := by simp; linarith
    have h1 : HasSum (fun n => u * term K (a : ℂ) u (n + 1)) (u * (F u - term K (a:ℂ) u 0)) := by
      have := (hasSum_nat_add_iff' 1).mpr (hsum u hu).hasSum
      simpa [Finset.sum_range_one] using this.mul_left u
    have h2 : HasSum (fun n => u * term K (a : ℂ) u (n + 1)) (K u * F (u + a)) := by
      simp_rw [hshift u hu]
      exact (hsum _ hua).hasSum.mul_left (K u)
    have h3 := h1.unique h2
    have hu0 : u ≠ 0 := by
      intro h; rw [h] at hu; simp at hu; linarith
    have ht0 : u * term K (a : ℂ) u 0 = 1 := by
      simp [term, hu0]
    rw [← h3, mul_sub, ht0]
  have hFb : ∀ v : ℂ, U ≤ v.re → ‖F v‖ ≤ ∑' n, b n := fun v hv =>
    tsum_of_norm_bounded hbs.hasSum (hterm v hv)
  refine ⟨F, fun u hu => (hsum u hu).hasSum, hFE, ⟨∑' n, b n, hFb⟩, ?_⟩
  intro G hG ⟨C, hC⟩ u hu
  set C0 := C + ∑' n, b n with hC0
  have hHb : ∀ v : ℂ, U ≤ v.re → ‖G v - F v‖ ≤ C0 := fun v hv =>
    (norm_sub_le _ _).trans (add_le_add (hC v hv) (hFb v hv))
  have hHeq : ∀ v, U ≤ v.re → v * (G v - F v) = K v * (G (v + a) - F (v + a)) := by
    intro v hv
    have h1 := hG v hv
    have h2 := hFE v hv
    linear_combination h1 - h2
  have P : ∀ n : ℕ, ∀ v : ℂ, U ≤ v.re →
      ‖G v - F v‖ * ∏ j ∈ Finset.range n, ‖v + (j : ℂ) * (a : ℂ)‖ ≤ C0 * M ^ n := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hHb v hv
    | succ n ih =>
      intro v hv
      have hva : U ≤ (v + a).re := by simp; linarith
      rw [Finset.prod_range_succ' (fun j => ‖v + (j : ℂ) * (a : ℂ)‖)]
      have e1 : ∀ j : ℕ, v + ((j + 1 : ℕ) : ℂ) * (a : ℂ) = v + (a : ℂ) + (j : ℂ) * (a : ℂ) := by
        intro j; push_cast; ring
      simp only [e1, Nat.cast_zero, zero_mul, add_zero]
      have hn := congrArg norm (hHeq v hv)
      rw [norm_mul, norm_mul] at hn
      have hk := hK v hv
      have hP0 : 0 ≤ ∏ j ∈ Finset.range n, ‖v + (a : ℂ) + (j : ℂ) * (a : ℂ)‖ :=
        Finset.prod_nonneg fun _ _ => norm_nonneg _
      calc ‖G v - F v‖ * ((∏ j ∈ Finset.range n, ‖v + (a : ℂ) + (j : ℂ) * (a : ℂ)‖) * ‖v‖)
          = (‖v‖ * ‖G v - F v‖) * ∏ j ∈ Finset.range n, ‖v + (a : ℂ) + (j : ℂ) * (a : ℂ)‖ := by ring
        _ = ‖K v‖ * (‖G (v + a) - F (v + a)‖ *
              ∏ j ∈ Finset.range n, ‖v + (a : ℂ) + (j : ℂ) * (a : ℂ)‖) := by rw [hn]; ring
        _ ≤ M * (‖G (v + a) - F (v + a)‖ *
              ∏ j ∈ Finset.range n, ‖v + (a : ℂ) + (j : ℂ) * (a : ℂ)‖) :=
            mul_le_mul_of_nonneg_right hk (mul_nonneg (norm_nonneg _) hP0)
        _ ≤ M * (C0 * M ^ n) := mul_le_mul_of_nonneg_left (ih _ hva) hM
        _ = C0 * M ^ (n + 1) := by ring
  have hlim : Tendsto (fun n : ℕ => C0 * ((M / c) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (M / c)).const_mul C0
  have hle : ∀ n : ℕ, ‖G u - F u‖ ≤ C0 * ((M / c) ^ n / n.factorial) := by
    intro n
    have h1 := P n u hu
    have h2 := LB u hu n
    have hpos : 0 < c ^ n * (n.factorial : ℝ) := by positivity
    have h3 : ‖G u - F u‖ * (c ^ n * n.factorial) ≤ C0 * M ^ n :=
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans h1
    rw [show C0 * ((M / c) ^ n / n.factorial) = C0 * M ^ n / (c ^ n * n.factorial) by
      rw [div_pow]; field_simp]
    rwa [le_div_iff₀ hpos]
  have h0 := ge_of_tendsto' hlim hle
  have : G u - F u = 0 := norm_le_zero_iff.mp h0
  exact sub_eq_zero.mp this
