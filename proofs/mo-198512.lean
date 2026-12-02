import OMAStatements.S_mo_198512
import Mathlib

lemma OMA.aux198512_conv (s : ℂ) (hs : 1 < s.re) :
    ∃ z : ℂ, Filter.Tendsto (OMA.S_mo_198512.rect s) Filter.atTop (nhds z) := by
  set g : ℕ × ℕ → ℂ := fun p => OMA.S_mo_198512.term s p.1 p.2 with hg
  have hb : Summable (fun p : ℕ × ℕ => ((p.1 : ℝ) ^ s.re)⁻¹ * ((p.2 : ℝ) ^ s.re)⁻¹) :=
    Summable.mul_of_nonneg (Real.summable_nat_rpow_inv.mpr hs)
      (Real.summable_nat_rpow_inv.mpr hs) (fun n => by positivity) (fun n => by positivity)
  have hsum : Summable g := by
    refine Summable.of_norm_bounded hb ?_
    rintro ⟨m, n⟩
    simp only [hg, OMA.S_mo_198512.term]
    split_ifs with h
    · obtain ⟨-, hm, hn⟩ := h
      have hm0 : 0 < m := by omega
      have hn0 : 0 < n := by omega
      rw [norm_mul, norm_mul, norm_div, norm_div, norm_one,
        Complex.norm_natCast_cpow_of_pos hm0, Complex.norm_natCast_cpow_of_pos hn0]
      have hj : ‖(jacobiSym (m : ℤ) n : ℂ)‖ ≤ 1 := by
        rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> simp [h]
      have : 0 ≤ 1 / (m : ℝ) ^ s.re * (1 / (n : ℝ) ^ s.re) := by positivity
      calc ‖(jacobiSym (m : ℤ) n : ℂ)‖ * (1 / (m : ℝ) ^ s.re * (1 / (n : ℝ) ^ s.re))
          ≤ 1 * (1 / (m : ℝ) ^ s.re * (1 / (n : ℝ) ^ s.re)) :=
            mul_le_mul_of_nonneg_right hj this
        _ = _ := by simp only [one_div, one_mul]
    · simp only [norm_zero]; positivity
  refine ⟨∑' p, g p, ?_⟩
  have h1 := hsum.hasSum
  have h2 : Filter.Tendsto (fun p : ℕ × ℕ => Finset.range p.1 ×ˢ Finset.range p.2)
      Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_finset_of_monotone
    · intro p q hpq
      exact Finset.product_subset_product (Finset.range_subset_range.2 hpq.1)
        (Finset.range_subset_range.2 hpq.2)
    · intro x
      exact ⟨(x.1 + 1, x.2 + 1), by simp⟩
  have h3 := (h1.comp h2)
  refine h3.congr ?_
  intro p
  simp only [Function.comp, OMA.S_mo_198512.rect, Finset.sum_product_right, hg]
lemma OMA.aux198512_div (t : ℝ) (ht1 : t ≤ 1) :
    ¬ ∃ z : ℂ, Filter.Tendsto (OMA.S_mo_198512.rect (t : ℂ)) Filter.atTop (nhds z) := by
  rintro ⟨z, hz⟩
  have hsh : Filter.Tendsto (fun p : ℕ × ℕ => (p.1 + 1, p.2)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha => ?_⟩
    exact ⟨le_trans ha.1 (Nat.le_succ _), ha.2⟩
  have hz1 := hz.comp hsh
  have hD := hz1.sub hz
  rw [sub_self] at hD
  obtain ⟨⟨M0, N0⟩, H⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hD 1 one_pos)
  set k : ℕ := 2 * M0 + 1 with hk
  set M : ℕ := k ^ 2 with hMdef
  have hk1 : 1 ≤ k := by omega
  have hMM0 : M0 ≤ M := by nlinarith
  have hM4 : M % 4 = 1 := by
    have : M = 4 * (M0 * M0 + M0) + 1 := by rw [hMdef, hk]; ring
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by positivity
    exact_mod_cast this
  set a : ℕ → ℝ := fun n => if Nat.Coprime M n ∧ M % 4 = 1 ∧ n % 4 = 1 then
    ((M : ℝ) ^ t)⁻¹ * ((n : ℝ) ^ t)⁻¹ else 0 with ha
  have ha0 : ∀ n, 0 ≤ a n := by
    intro n; simp only [ha]; split_ifs <;> positivity
  have hterm : ∀ n, OMA.S_mo_198512.term (t : ℂ) M n = ((a n : ℝ) : ℂ) := by
    intro n
    simp only [OMA.S_mo_198512.term, ha]
    split_ifs with h
    · have hc : Nat.Coprime k n := Nat.Coprime.coprime_dvd_left (dvd_pow_self k two_ne_zero) h.1
      have hj : jacobiSym ((M : ℕ) : ℤ) n = 1 := by
        rw [hMdef]; push_cast
        apply jacobiSym.sq_one'
        rw [Int.gcd_natCast_natCast]; exact hc
      rw [hj]
      push_cast
      rw [Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
      push_cast
      simp only [one_div, one_mul]
    · simp
  have hDeq : ∀ N, OMA.S_mo_198512.rect (t : ℂ) (M + 1, N) - OMA.S_mo_198512.rect (t : ℂ) (M, N)
      = ((∑ n ∈ Finset.range N, a n : ℝ) : ℂ) := by
    intro N
    simp only [OMA.S_mo_198512.rect, ← Finset.sum_sub_distrib, Finset.sum_range_succ,
      add_sub_cancel_left, hterm]
    push_cast; rfl
  obtain ⟨J, hJ⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop
    (4 * (k : ℝ) * (M : ℝ) ^ t)).exists
  set N := 4 * k * J + N0 + 1 with hN
  have key := H (M, N) ⟨hMM0, by simp only [hN]; omega⟩
  simp only [Function.comp, dist_zero_right] at key
  rw [hDeq N, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun n _ => ha0 n)] at key
  have hinj : Set.InjOn (fun j : ℕ => 4 * k * j + 1) (Finset.range J) := by
    intro x _ y _ hxy
    simp only at hxy
    have : 4 * k * x = 4 * k * y := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hsub : (Finset.range J).image (fun j : ℕ => 4 * k * j + 1) ⊆ Finset.range N := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
    obtain ⟨j, hj, rfl⟩ := hx
    have := Nat.mul_le_mul_left (4 * k) (show j + 1 ≤ J from hj)
    rw [Nat.mul_add] at this
    omega
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => ha0 n)
  rw [Finset.sum_image hinj] at hle
  have hpt : ∀ j ∈ Finset.range J,
      ((M : ℝ) ^ t)⁻¹ * (1 / (4 * (k : ℝ))) * (1 / ((j : ℝ) + 1)) ≤ a (4 * k * j + 1) := by
    intro j _
    have hcop : Nat.Coprime M (4 * k * j + 1) := by
      apply Nat.Coprime.pow_left
      have := (Nat.coprime_mul_left_add_right k 1 (4 * j)).2 (Nat.coprime_one_right k)
      rwa [show k * (4 * j) + 1 = 4 * k * j + 1 by ring] at this
    have h4 : (4 * k * j + 1) % 4 = 1 := by
      rw [show 4 * k * j + 1 = 4 * (k * j) + 1 by ring]; omega
    simp only [ha, if_pos (And.intro hcop (And.intro hM4 h4))]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hx1 : (1 : ℝ) ≤ ((4 * k * j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ 4 * k * j + 1)
    have hp : ((4 * k * j + 1 : ℕ) : ℝ) ^ t ≤ ((4 * k * j + 1 : ℕ) : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hx1 ht1
      rwa [Real.rpow_one] at this
    have hpos : 0 < ((4 * k * j + 1 : ℕ) : ℝ) ^ t := Real.rpow_pos_of_pos (by linarith) _
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hq : ((4 * k * j + 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) * ((j : ℝ) + 1) := by
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      push_cast; nlinarith
    rw [one_div_mul_one_div, one_div]
    apply inv_anti₀ hpos
    linarith
  have hlow := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum] at hlow
  have hMt : 0 < (M : ℝ) ^ t := Real.rpow_pos_of_pos hMpos _
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have : 1 ≤ ((M : ℝ) ^ t)⁻¹ * (1 / (4 * (k : ℝ))) *
      ∑ j ∈ Finset.range J, 1 / ((j : ℝ) + 1) := by
    rw [mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hMt, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_198512.main := by
  constructor
  · intro s hs
    exact OMA.aux198512_conv s hs
  · intro σ hσ
    by_contra hlt
    push Not at hlt
    have h1 : σ < (σ + 1) / 2 := by linarith
    have h2 : (σ + 1) / 2 ≤ 1 := by linarith
    apply OMA.aux198512_div ((σ + 1) / 2) h2
    exact hσ (((σ + 1) / 2 : ℝ) : ℂ) (by simpa using h1)
