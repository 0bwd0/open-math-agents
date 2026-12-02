import OMAStatements.S_mo_89413

/-!
# Proof of Convexity of Jacobi's Theta Function on [0, 1]

We prove that `OMA.S_mo_89413.theta` is convex on `[0, 1]` via four elementary steps:
1. On `[0, 63 / 100]`, we pair consecutive terms `q ^ ((2 * m) ^ 2) - q ^ ((2 * m + 1) ^ 2)`
   for `m >= 1` and show each pair has nonnegative second derivative on `(0, 63 / 100)`.
2. On `(0, 1)`, we apply Poisson summation (`Real.tsum_exp_neg_mul_int_sq`) to
   `theta(q) = 2 * theta_3(q ^ 4) - theta_3(q)` to obtain the modular representation
   `theta(q) = 2 * sqrt(pi / s) * sum_{m >= 0} exp(-pi ^ 2 * (2 * m + 1) ^ 2 / (4 * s))`
   with `s = -log q`. Each summand has nonnegative second derivative on `(exp(-1 / 2), 1)`,
   yielding convexity on `[exp(-1 / 2), 1)`.
3. Since `exp(-1 / 2) < 63 / 100`, we glue convexity on `[0, 63 / 100]` and `[exp(-1 / 2), 1)`
   into convexity on `[0, 1)`.
4. Using the modular representation, `theta(q) -> 0 = theta(1)` as `q -> 1^-`, which extends
   convexity from `[0, 1)` to `[0, 1]`.
-/

namespace OMA.S_mo_89413_Proof

open Filter Topology Set

/-! ## General Convexity Helpers -/

private lemma convexOn_of_tendsto {s : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hF : ∀ n, ConvexOn ℝ s (F n))
    (hlim : ∀ x ∈ s, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    ConvexOn ℝ s f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have hz : a • x + b • y ∈ s := hs hx hy ha hb hab
  have h1 := hlim _ hz
  have h2 : Tendsto (fun n => a • F n x + b • F n y) atTop (𝓝 (a • f x + b • f y)) := by
    simp only [smul_eq_mul]
    exact (tendsto_const_nhds.mul (hlim x hx)).add (tendsto_const_nhds.mul (hlim y hy))
  exact le_of_tendsto_of_tendsto' h1 h2 (fun n => (hF n).2 hx hy ha hb hab)

private lemma convexOn_tsum {s : Set ℝ} {g : ℕ → ℝ → ℝ}
    (hs : Convex ℝ s)
    (hg_cvx : ∀ n, ConvexOn ℝ s (g n))
    (hg_sum : ∀ x ∈ s, Summable (fun n => g n x)) :
    ConvexOn ℝ s (fun x => ∑' n, g n x) := by
  refine convexOn_of_tendsto hs (fun N => ?_) (fun x hx => (hg_sum x hx).hasSum.tendsto_sum_nat)
  induction N with
  | zero =>
    simpa only [Finset.range_zero, Finset.sum_empty] using convexOn_const (0 : ℝ) hs
  | succ N ih =>
    have hadd : ConvexOn ℝ s ((fun x => ∑ i ∈ Finset.range N, g i x) + g N) :=
      ih.add (hg_cvx N)
    refine hadd.congr (fun x _ => ?_)
    simp only [Pi.add_apply, Finset.sum_range_succ]

private lemma slope_le_of_le_parts {f : ℝ → ℝ} {u v w m : ℝ}
    (huv : u < v) (hvw : v < w)
    (h1 : m ≤ (f v - f u) / (v - u)) (h2 : m ≤ (f w - f v) / (w - v)) :
    m ≤ (f w - f u) / (w - u) := by
  rw [le_div_iff₀ (by linarith)] at h1 h2 ⊢
  nlinarith

private lemma slope_le_of_parts_le {f : ℝ → ℝ} {u v w M : ℝ}
    (huv : u < v) (hvw : v < w)
    (h1 : (f v - f u) / (v - u) ≤ M) (h2 : (f w - f v) / (w - v) ≤ M) :
    (f w - f u) / (w - u) ≤ M := by
  rw [div_le_iff₀ (by linarith)] at h1 h2 ⊢
  nlinarith

private lemma convexOn_Ico_of_overlap {f : ℝ → ℝ} {a b : ℝ}
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (h1 : ConvexOn ℝ (Icc (0 : ℝ) b) f)
    (h2 : ConvexOn ℝ (Ico a 1) f) :
    ConvexOn ℝ (Ico (0 : ℝ) 1) f := by
  refine convexOn_of_slope_mono_adjacent Set.ordConnected_Ico.convex ?_
  intro x y z hx hz hxy hyz
  by_cases hzb : z ≤ b
  · exact h1.slope_mono_adjacent ⟨hx.1, (hxy.trans hyz).le.trans hzb⟩
      ⟨hx.1.trans (hxy.trans hyz).le, hzb⟩ hxy hyz
  push_neg at hzb
  by_cases hax : a ≤ x
  · exact h2.slope_mono_adjacent ⟨hax, hx.2⟩ ⟨hax.trans (hxy.trans hyz).le, hz.2⟩ hxy hyz
  push_neg at hax
  have ha_mem1 : a ∈ Icc (0 : ℝ) b := ⟨ha0.le, hab.le⟩
  have hb_mem1 : b ∈ Icc (0 : ℝ) b := ⟨ha0.le.trans hab.le, le_rfl⟩
  have ha_mem2 : a ∈ Ico a 1 := ⟨le_rfl, hab.trans hb1⟩
  have hx_mem1 : x ∈ Icc (0 : ℝ) b := ⟨hx.1, hax.le.trans hab.le⟩
  have hz_mem2 : z ∈ Ico a 1 := ⟨hab.le.trans hzb.le, hz.2⟩
  rcases lt_trichotomy y a with hya | rfl | hay
  · have hs1 : (f y - f x) / (y - x) ≤ (f a - f y) / (a - y) :=
      h1.slope_mono_adjacent hx_mem1 ha_mem1 hxy hya
    have hs2 : (f a - f y) / (a - y) ≤ (f b - f a) / (b - a) :=
      h1.slope_mono_adjacent ⟨hx.1.trans hxy.le, hya.le.trans hab.le⟩ hb_mem1 hya hab
    have hs3 : (f b - f a) / (b - a) ≤ (f z - f a) / (z - a) :=
      h2.secant_mono_aux2 ha_mem2 hz_mem2 hab hzb
    exact slope_le_of_le_parts hya (hab.trans hzb) hs1 (hs1.trans (hs2.trans hs3))
  · have hs1 : (f y - f x) / (y - x) ≤ (f b - f y) / (b - y) :=
      h1.slope_mono_adjacent hx_mem1 hb_mem1 hxy hab
    have hs2 : (f b - f y) / (b - y) ≤ (f z - f y) / (z - y) :=
      h2.secant_mono_aux2 ha_mem2 hz_mem2 hab hzb
    exact hs1.trans hs2
  · rcases lt_trichotomy y b with hyb | rfl | hby
    · have hs1 : (f y - f x) / (y - x) ≤ (f y - f a) / (y - a) :=
        h1.secant_mono_aux3 hx_mem1 ⟨ha0.le.trans hay.le, hyb.le⟩ hax hay
      have hs2 : (f y - f a) / (y - a) ≤ (f z - f y) / (z - y) :=
        h2.slope_mono_adjacent ha_mem2 hz_mem2 hay hyz
      exact hs1.trans hs2
    · have hs1 : (f y - f x) / (y - x) ≤ (f y - f a) / (y - a) :=
        h1.secant_mono_aux3 hx_mem1 hb_mem1 hax hab
      have hs2 : (f y - f a) / (y - a) ≤ (f z - f y) / (z - y) :=
        h2.slope_mono_adjacent ha_mem2 hz_mem2 hab hyz
      exact hs1.trans hs2
    · have hs1 : (f b - f x) / (b - x) ≤ (f b - f a) / (b - a) :=
        h1.secant_mono_aux3 hx_mem1 hb_mem1 hax hab
      have hs2 : (f b - f a) / (b - a) ≤ (f y - f b) / (y - b) :=
        h2.slope_mono_adjacent ha_mem2 ⟨hab.le.trans hby.le, hyz.trans hz.2⟩ hab hby
      have hs3 : (f y - f b) / (y - b) ≤ (f z - f y) / (z - y) :=
        h2.slope_mono_adjacent ⟨hab.le, hb1⟩ hz_mem2 hby hyz
      exact slope_le_of_parts_le (hax.trans hab) hby (hs1.trans (hs2.trans hs3)) hs3

private lemma convexOn_Icc_of_Ico_tendsto {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Ico (0 : ℝ) 1) f)
    (hlim : Tendsto f (𝓝[<] 1) (𝓝 (f 1))) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) f := by
  refine LinearOrder.convexOn_of_lt Set.ordConnected_Icc.convex ?_
  intro x hx y hy hxy a b ha hb hab
  rcases hy.2.eq_or_lt with rfl | hy1
  · have hx1 : x < 1 := hxy
    have hz0 : 0 < a * x + b * 1 := by nlinarith [hx.1]
    have hz1 : a * x + b * 1 < 1 := by nlinarith
    have hcont_z : ContinuousAt f (a * x + b * 1) := by
      refine hf.continuousOn_interior.continuousAt ?_
      rw [interior_Ico]
      exact isOpen_Ioo.mem_nhds ⟨hz0, hz1⟩
    have ht_id : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hlin : Tendsto (fun t : ℝ => a * x + b * t) (𝓝[<] 1) (𝓝 (a * x + b * 1)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul ht_id)
    have h_lhs : Tendsto (fun t : ℝ => f (a * x + b * t)) (𝓝[<] 1) (𝓝 (f (a * x + b * 1))) :=
      hcont_z.tendsto.comp hlin
    have h_rhs : Tendsto (fun t : ℝ => a * f x + b * f t) (𝓝[<] 1) (𝓝 (a * f x + b * f 1)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul hlim)
    have hev : ∀ᶠ t : ℝ in 𝓝[<] 1, f (a * x + b * t) ≤ a * f x + b * f t := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      simpa only [smul_eq_mul] using
        hf.2 ⟨hx.1, hx1⟩ ⟨ht.1.le, ht.2⟩ ha.le hb.le hab
    simpa only [smul_eq_mul] using le_of_tendsto_of_tendsto h_lhs h_rhs hev
  · exact hf.2 ⟨hx.1, hxy.trans hy1⟩ ⟨hy.1, hy1⟩ ha.le hb.le hab

/-! ## Region 1: Convexity on [0, 63 / 100] -/

private lemma summable_pow_sq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => q ^ (n ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => pow_nonneg hq0 _) (fun n => ?_)
    (summable_geometric_of_lt_one hq0 hq1)
  exact pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)

private lemma summable_theta_terms {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq0 hq1) (fun n => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg hq0 _)]
  exact pow_le_pow_of_le_one hq0 hq1.le (by nlinarith)

private def pairTerm (k : ℕ) (q : ℝ) : ℝ :=
  q ^ ((2 * (k + 1)) ^ 2) - q ^ ((2 * (k + 1) + 1) ^ 2)

private lemma summable_pairTerm {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => pairTerm k q) := by
  have ha : Summable (fun n : ℕ => q ^ (n ^ 2)) := summable_pow_sq hq0 hq1
  have h1 : Summable (fun k : ℕ => q ^ ((2 * (k + 1)) ^ 2)) :=
    ha.comp_injective (show Function.Injective (fun k : ℕ => 2 * (k + 1)) from
      fun x y h => by dsimp only at h; omega)
  have h2 : Summable (fun k : ℕ => q ^ ((2 * (k + 1) + 1) ^ 2)) :=
    ha.comp_injective (show Function.Injective (fun k : ℕ => 2 * (k + 1) + 1) from
      fun x y h => by dsimp only at h; omega)
  exact h1.sub h2

private lemma theta_eq_pair_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    OMA.S_mo_89413.theta q = (1 - 2 * q) + 2 * ∑' k : ℕ, pairTerm k q := by
  let f : ℕ → ℝ := fun n => (-1 : ℝ) ^ (n + 1) * q ^ ((n + 1) ^ 2)
  have hf : Summable f := summable_theta_terms hq0 hq1
  have hg : Summable (fun m : ℕ => f (m + 1)) := (summable_nat_add_iff 1).2 hf
  have he : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hg.comp_injective (show Function.Injective (fun k : ℕ => 2 * k) from
      fun x y h => by dsimp only at h; omega)
  have ho : Summable (fun k : ℕ => f (2 * k + 1 + 1)) :=
    hg.comp_injective (show Function.Injective (fun k : ℕ => 2 * k + 1) from
      fun x y h => by dsimp only at h; omega)
  have hsplit : (∑' k : ℕ, f (2 * k + 1)) + ∑' k : ℕ, f (2 * k + 1 + 1) =
      ∑' m : ℕ, f (m + 1) :=
    tsum_even_add_odd (f := fun m : ℕ => f (m + 1)) he ho
  have hcomb : (∑' m : ℕ, f (m + 1)) = ∑' k : ℕ, pairTerm k q := by
    rw [← hsplit, ← he.tsum_add ho]
    refine tsum_congr (fun k => ?_)
    dsimp [f, pairTerm]
    have hneg1 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
      norm_num
    have hneg2 : (-1 : ℝ) ^ (2 * k + 1 + 1 + 1) = -1 := by
      rw [show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]
      norm_num
    have he1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hneg1, hneg2, he1]
    ring
  have hf0 : f 0 = -q := by
    dsimp [f]
    ring
  have htheta : OMA.S_mo_89413.theta q = 1 + 2 * ∑' n : ℕ, f n := by
    simp only [OMA.S_mo_89413.theta, hq1.ne, ↓reduceIte, f]
  rw [htheta, hf.tsum_eq_zero_add, hf0, hcomb]
  ring

private lemma pairTerm_convex (k : ℕ) :
    ConvexOn ℝ (Icc (0 : ℝ) (63 / 100)) (pairTerm k) := by
  let m : ℕ := k + 1
  let a : ℕ := (2 * m) ^ 2
  let b : ℕ := (2 * m + 1) ^ 2
  let f' : ℝ → ℝ := fun q => (a : ℝ) * q ^ (a - 1) - (b : ℝ) * q ^ (b - 1)
  let f'' : ℝ → ℝ := fun q =>
    (a : ℝ) * (((a - 1 : ℕ) : ℝ) * q ^ (a - 1 - 1)) -
    (b : ℝ) * (((b - 1 : ℕ) : ℝ) * q ^ (b - 1 - 1))
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'')
    Set.ordConnected_Icc.convex ?_ ?_ ?_ ?_
  · exact ((continuous_pow a).sub (continuous_pow b)).continuousOn
  · intro q _
    exact ((hasDerivAt_pow a q).sub (hasDerivAt_pow b q)).hasDerivWithinAt
  · intro q _
    exact (((hasDerivAt_pow (a - 1) q).const_mul (a : ℝ)).sub
      ((hasDerivAt_pow (b - 1) q).const_mul (b : ℝ))).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    have hq0 : 0 < q := hq.1
    have hq1 : q < 63 / 100 := hq.2
    have ha_nat : a = 4 * m ^ 2 := by dsimp [a]; ring
    have hb_nat : b = 4 * m ^ 2 + 4 * m + 1 := by dsimp [b]; ring
    have hm_ge1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le k)
    have hm2 : 2 ≤ 4 * m ^ 2 := by nlinarith
    have ha_pos : 1 ≤ a := by rw [ha_nat]; omega
    have hb_pos : 1 ≤ b := by rw [hb_nat]; omega
    have hexp : b - 1 - 1 = (a - 1 - 1) + (4 * m + 1) := by
      rw [ha_nat, hb_nat]; omega
    have hq_pow : q ^ (b - 1 - 1) = q ^ (a - 1 - 1) * q ^ (4 * m + 1) := by
      rw [hexp, pow_add]
    have hq5 : q ^ (4 * m + 1) ≤ (63 / 100 : ℝ) ^ 5 := by
      calc
        q ^ (4 * m + 1) ≤ q ^ 5 :=
          pow_le_pow_of_le_one hq0.le (by linarith) (by omega)
        _ ≤ (63 / 100 : ℝ) ^ 5 := by gcongr
    have hq_le : q ^ (4 * m + 1) ≤ 1 / 6 := hq5.trans (by norm_num)
    have ha_cast : (a : ℝ) = 4 * (m : ℝ) ^ 2 := by
      rw [ha_nat]; push_cast; ring
    have ha1_cast : ((a - 1 : ℕ) : ℝ) = 4 * (m : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub ha_pos, ha_cast, Nat.cast_one]
    have hb_cast : (b : ℝ) = 4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + 1 := by
      rw [hb_nat]; push_cast; ring
    have hb1_cast : ((b - 1 : ℕ) : ℝ) = 4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) := by
      rw [Nat.cast_sub hb_pos, hb_cast, Nat.cast_one]; ring
    have hm1_nonneg : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
      linarith
    have hpoly : (b : ℝ) * ((b - 1 : ℕ) : ℝ) ≤ 6 * ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) := by
      have hdiff : 6 * ((a : ℝ) * ((a - 1 : ℕ) : ℝ)) - (b : ℝ) * ((b - 1 : ℕ) : ℝ) =
          80 * ((m : ℝ) - 1) ^ 4 + 288 * ((m : ℝ) - 1) ^ 3 +
          340 * ((m : ℝ) - 1) ^ 2 + 132 * ((m : ℝ) - 1) := by
        rw [ha_cast, ha1_cast, hb_cast, hb1_cast]; ring
      have hnn : 0 ≤ 80 * ((m : ℝ) - 1) ^ 4 + 288 * ((m : ℝ) - 1) ^ 3 +
          340 * ((m : ℝ) - 1) ^ 2 + 132 * ((m : ℝ) - 1) := by positivity
      linarith
    have hinner : 0 ≤ (a : ℝ) * ((a - 1 : ℕ) : ℝ) -
        (b : ℝ) * ((b - 1 : ℕ) : ℝ) * q ^ (4 * m + 1) := by
      have hb_nn : 0 ≤ (b : ℝ) * ((b - 1 : ℕ) : ℝ) := by positivity
      have hmul : (b : ℝ) * ((b - 1 : ℕ) : ℝ) * q ^ (4 * m + 1) ≤
          (b : ℝ) * ((b - 1 : ℕ) : ℝ) * (1 / 6) :=
        mul_le_mul_of_nonneg_left hq_le hb_nn
      linarith
    have hfactor : f'' q = q ^ (a - 1 - 1) *
        ((a : ℝ) * ((a - 1 : ℕ) : ℝ) - (b : ℝ) * ((b - 1 : ℕ) : ℝ) * q ^ (4 * m + 1)) := by
      dsimp [f'']
      rw [hq_pow]
      ring
    rw [hfactor]
    exact mul_nonneg (pow_nonneg hq0.le _) hinner

private lemma theta_convex_left :
    ConvexOn ℝ (Icc (0 : ℝ) (63 / 100)) OMA.S_mo_89413.theta := by
  have hsum : ConvexOn ℝ (Icc (0 : ℝ) (63 / 100)) (fun q => ∑' k : ℕ, pairTerm k q) :=
    convexOn_tsum Set.ordConnected_Icc.convex pairTerm_convex
      (fun q hq => summable_pairTerm hq.1 (hq.2.trans_lt (by norm_num)))
  have hscaled : ConvexOn ℝ (Icc (0 : ℝ) (63 / 100)) (fun q => (2 : ℝ) • ∑' k : ℕ, pairTerm k q) :=
    hsum.smul (by norm_num : (0 : ℝ) ≤ 2)
  have haff : ConvexOn ℝ (Icc (0 : ℝ) (63 / 100)) (fun q : ℝ => 1 - 2 * q) := by
    refine ⟨Set.ordConnected_Icc.convex, fun x _ y _ a b _ _ hab => ?_⟩
    simp only [smul_eq_mul]
    rw [show a * (1 - 2 * x) + b * (1 - 2 * y) = (a + b) - 2 * (a * x + b * y) by ring, hab]
  refine (haff.add hscaled).congr (fun q hq => ?_)
  simp only [Pi.add_apply, smul_eq_mul]
  exact (theta_eq_pair_sum hq.1 (hq.2.trans_lt (by norm_num))).symm

/-! ## Poisson Summation Identity for Theta on (0, 1) -/

private noncomputable def gaussSum (c : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)

private lemma summable_exp_neg_mul_nat_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_)
    (summable_geometric_of_lt_one hr0 hr1)
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : n ≤ n ^ 2)
  nlinarith

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa only [Int.cast_natCast] using summable_exp_neg_mul_nat_sq hc
  · simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using summable_exp_neg_mul_nat_sq hc

private lemma tsum_int_even_eq {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ n : ℤ, f (-n) = f n) :
    ∑' n : ℤ, f n = f 0 + 2 * ∑' n : ℕ, f ((n : ℤ) + 1) := by
  have hf1 : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    hf.comp_injective (show Function.Injective (fun n : ℕ => (n : ℤ) + 1) from
      fun a b h => by dsimp only at h; omega)
  have hf2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hf.comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) from
      fun a b h => by dsimp only at h; omega)
  rw [tsum_of_add_one_of_neg_add_one hf1 hf2]
  have heq : (∑' n : ℕ, f (-((n : ℤ) + 1))) = ∑' n : ℕ, f ((n : ℤ) + 1) :=
    tsum_congr (fun n => heven ((n : ℤ) + 1))
  rw [heq]
  ring

private lemma gaussSum_eq_two_mul_nat_sub_one {c : ℝ} (hc : 0 < c) :
    gaussSum c = 2 * (∑' n : ℕ, Real.exp (-c * (n : ℝ) ^ 2)) - 1 := by
  have hsum_int := summable_exp_neg_mul_int_sq hc
  have hsum_nat := summable_exp_neg_mul_nat_sq hc
  have heven : ∀ n : ℤ, Real.exp (-c * ((-n : ℤ) : ℝ) ^ 2) = Real.exp (-c * (n : ℝ) ^ 2) := by
    intro n
    push_cast
    rw [neg_sq]
  have h1 := tsum_int_even_eq hsum_int heven
  have h2 := hsum_nat.tsum_eq_zero_add
  have h0_int : Real.exp (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  have h0_nat : Real.exp (-c * ((0 : ℕ) : ℝ) ^ 2) = 1 := by simp
  rw [h0_int] at h1
  rw [h0_nat] at h2
  have h3 : (∑' n : ℕ, Real.exp (-c * (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2)) =
      ∑' n : ℕ, Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    tsum_congr (fun n => by push_cast; rfl)
  unfold gaussSum
  rw [h1, h3, h2]
  ring

private lemma gaussSum_transform {c : ℝ} (hc : 0 < c) :
    gaussSum c = Real.sqrt (Real.pi / c) * gaussSum (Real.pi ^ 2 / c) := by
  have hpois := Real.tsum_exp_neg_mul_int_sq (div_pos hc Real.pi_pos)
  have hlhs : (∑' n : ℤ, Real.exp (-Real.pi * (c / Real.pi) * (n : ℝ) ^ 2)) = gaussSum c := by
    unfold gaussSum
    refine tsum_congr (fun n => ?_)
    congr 1
    field_simp [Real.pi_ne_zero]
  have hrhs : (∑' n : ℤ, Real.exp (-Real.pi / (c / Real.pi) * (n : ℝ) ^ 2)) =
      gaussSum (Real.pi ^ 2 / c) := by
    unfold gaussSum
    refine tsum_congr (fun n => ?_)
    congr 1
    field_simp [hc.ne', Real.pi_ne_zero] <;> ring
  have hcoef : (1 : ℝ) / (c / Real.pi) ^ (1 / 2 : ℝ) = Real.sqrt (Real.pi / c) := by
    rw [one_div, ← Real.rpow_neg (div_nonneg hc.le Real.pi_pos.le),
      Real.rpow_neg_eq_inv_rpow, inv_div, ← Real.sqrt_eq_rpow]
  rw [hlhs, hrhs, hcoef] at hpois
  exact hpois

private lemma gaussSum_sub_four_mul {d : ℝ} (hd : 0 < d) :
    gaussSum d - gaussSum (4 * d) =
      2 * ∑' m : ℕ, Real.exp (-d * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
  rw [gaussSum_eq_two_mul_nat_sub_one hd, gaussSum_eq_two_mul_nat_sub_one (by positivity)]
  have h4 : (∑' k : ℕ, Real.exp (-(4 * d) * (k : ℝ) ^ 2)) =
      ∑' k : ℕ, Real.exp (-d * ((2 * k : ℕ) : ℝ) ^ 2) := by
    refine tsum_congr (fun k => ?_)
    congr 1
    push_cast
    ring
  rw [h4]
  let b : ℕ → ℝ := fun n => Real.exp (-d * (n : ℝ) ^ 2)
  have hb : Summable b := summable_exp_neg_mul_nat_sq hd
  have hbe : Summable (fun k : ℕ => b (2 * k)) :=
    hb.comp_injective (show Function.Injective (fun k : ℕ => 2 * k) from
      fun x y h => by dsimp only at h; omega)
  have hbo : Summable (fun k : ℕ => b (2 * k + 1)) :=
    hb.comp_injective (show Function.Injective (fun k : ℕ => 2 * k + 1) from
      fun x y h => by dsimp only at h; omega)
  have heo : (∑' k : ℕ, b (2 * k)) + ∑' k : ℕ, b (2 * k + 1) = ∑' n : ℕ, b n :=
    tsum_even_add_odd (f := b) hbe hbo
  dsimp only [b] at heo
  linarith

private lemma theta_eq_two_gaussSum_sub {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    OMA.S_mo_89413.theta q = 2 * gaussSum (4 * (-Real.log q)) - gaussSum (-Real.log q) := by
  have hs : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  let a : ℕ → ℝ := fun n => q ^ (n ^ 2)
  have ha : Summable a := summable_pow_sq hq0.le hq1
  have ha_alt : Summable (fun n : ℕ => (-1 : ℝ) ^ n * a n) := ha.alternating
  have hae : Summable (fun k : ℕ => a (2 * k)) :=
    ha.comp_injective (show Function.Injective (fun k : ℕ => 2 * k) from
      fun x y h => by dsimp only at h; omega)
  have hao : Summable (fun k : ℕ => a (2 * k + 1)) :=
    ha.comp_injective (show Function.Injective (fun k : ℕ => 2 * k + 1) from
      fun x y h => by dsimp only at h; omega)
  have hsum_eo : (∑' k : ℕ, a (2 * k)) + ∑' k : ℕ, a (2 * k + 1) = ∑' n : ℕ, a n :=
    tsum_even_add_odd (f := a) hae hao
  have halt_e : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k) * a (2 * k)) :=
    ha_alt.comp_injective (show Function.Injective (fun k : ℕ => 2 * k) from
      fun x y h => by dsimp only at h; omega)
  have halt_o : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) * a (2 * k + 1)) :=
    ha_alt.comp_injective (show Function.Injective (fun k : ℕ => 2 * k + 1) from
      fun x y h => by dsimp only at h; omega)
  have halt_eo : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) * a (2 * k)) +
      (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) * a (2 * k + 1)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * a n :=
    tsum_even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n * a n) halt_e halt_o
  have he_eq : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) * a (2 * k)) = ∑' k : ℕ, a (2 * k) := by
    refine tsum_congr (fun k => ?_)
    rw [pow_mul]
    norm_num
  have ho_eq : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) * a (2 * k + 1)) = -(∑' k : ℕ, a (2 * k + 1)) := by
    rw [← tsum_neg]
    refine tsum_congr (fun k => ?_)
    rw [pow_succ, pow_mul]
    norm_num
  rw [he_eq, ho_eq] at halt_eo
  have hzero := ha_alt.tsum_eq_zero_add
  have ha0 : (-1 : ℝ) ^ 0 * a 0 = 1 := by simp [a]
  rw [ha0] at hzero
  have htheta : OMA.S_mo_89413.theta q = 1 + 2 * ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * a (n + 1) := by
    simp only [OMA.S_mo_89413.theta, hq1.ne, ↓reduceIte, a]
  have hgs_sum : (∑' n : ℕ, Real.exp (-(-Real.log q) * (n : ℝ) ^ 2)) = ∑' n : ℕ, a n := by
    refine tsum_congr (fun n => ?_)
    dsimp [a]
    rw [neg_neg, ← Real.rpow_natCast q (n ^ 2), Real.rpow_def_of_pos hq0]
    congr 1
    push_cast
    ring
  have hgs : gaussSum (-Real.log q) = 2 * (∑' n : ℕ, a n) - 1 := by
    rw [gaussSum_eq_two_mul_nat_sub_one hs, hgs_sum]
  have hg4s_sum : (∑' k : ℕ, Real.exp (-(4 * (-Real.log q)) * (k : ℝ) ^ 2)) =
      ∑' k : ℕ, a (2 * k) := by
    refine tsum_congr (fun k => ?_)
    dsimp [a]
    rw [← Real.rpow_natCast q ((2 * k) ^ 2), Real.rpow_def_of_pos hq0]
    congr 1
    push_cast
    ring
  have hg4s : gaussSum (4 * (-Real.log q)) = 2 * (∑' k : ℕ, a (2 * k)) - 1 := by
    rw [gaussSum_eq_two_mul_nat_sub_one (by positivity), hg4s_sum]
  rw [htheta, hgs, hg4s]
  linarith

private lemma theta_eq_poisson {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    OMA.S_mo_89413.theta q =
      2 * Real.sqrt (Real.pi / (-Real.log q)) *
        ∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * (-Real.log q))) := by
  set s : ℝ := -Real.log q
  have hs : 0 < s := neg_pos.mpr (Real.log_neg hq0 hq1)
  have h4s : 0 < 4 * s := by positivity
  rw [theta_eq_two_gaussSum_sub hq0 hq1, gaussSum_transform h4s, gaussSum_transform hs]
  have hsqrt4 : 2 * Real.sqrt (Real.pi / (4 * s)) = Real.sqrt (Real.pi / s) := by
    have h1 : Real.pi / (4 * s) = (1 / 2 : ℝ) ^ 2 * (Real.pi / s) := by
      field_simp [hs.ne'] <;> ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  have hd_pos : 0 < Real.pi ^ 2 / (4 * s) := by positivity
  have hd4 : 4 * (Real.pi ^ 2 / (4 * s)) = Real.pi ^ 2 / s := by
    field_simp [hs.ne']
  have hcomb : 2 * (Real.sqrt (Real.pi / (4 * s)) * gaussSum (Real.pi ^ 2 / (4 * s))) -
      Real.sqrt (Real.pi / s) * gaussSum (Real.pi ^ 2 / s) =
      Real.sqrt (Real.pi / s) * (gaussSum (Real.pi ^ 2 / (4 * s)) -
        gaussSum (4 * (Real.pi ^ 2 / (4 * s)))) := by
    rw [hd4, ← mul_assoc, hsqrt4]
    ring
  rw [hcomb, gaussSum_sub_four_mul hd_pos]
  rw [← mul_assoc, mul_comm (Real.sqrt (Real.pi / s)) 2]
  have hts : (∑' m : ℕ, Real.exp (-(Real.pi ^ 2 / (4 * s)) * ((2 * m + 1 : ℕ) : ℝ) ^ 2)) =
      ∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * s)) := by
    refine tsum_congr (fun m => ?_)
    congr 1
    push_cast
    field_simp [hs.ne'] <;> ring
  rw [hts]

/-! ## Region 2: Convexity on [exp(-1 / 2), 1) -/

private noncomputable def dualG (a s : ℝ) : ℝ :=
  s ^ (-(1 / 2 : ℝ)) * Real.exp (-a / s)

private noncomputable def dualG' (a s : ℝ) : ℝ :=
  (a / s ^ 2 - 1 / (2 * s)) * dualG a s

private noncomputable def dualG'' (a s : ℝ) : ℝ :=
  (a ^ 2 / s ^ 4 - 3 * a / s ^ 3 + 3 / (4 * s ^ 2)) * dualG a s

private lemma hasDerivAt_dualG {a s : ℝ} (hs : 0 < s) :
    HasDerivAt (dualG a) (dualG' a s) s := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ) - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hinv_raw : HasDerivAt (fun x : ℝ => -a / x) ((0 * s - -a * 1) / s ^ 2) s :=
    (hasDerivAt_const s (-a)).fun_div (hasDerivAt_id s) hs.ne'
  have hinv : HasDerivAt (fun x : ℝ => -a / x) (a / s ^ 2) s := by
    rwa [show (0 * s - -a * 1) / s ^ 2 = a / s ^ 2 by ring] at hinv_raw
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-a / x))
      (Real.exp (-a / s) * (a / s ^ 2)) s := hinv.exp
  have hmul : HasDerivAt (dualG a)
      ((-(1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ) - 1)) * Real.exp (-a / s) +
        s ^ (-(1 / 2 : ℝ)) * (Real.exp (-a / s) * (a / s ^ 2))) s :=
    h1.fun_mul h2
  have heq : (-(1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ) - 1)) * Real.exp (-a / s) +
      s ^ (-(1 / 2 : ℝ)) * (Real.exp (-a / s) * (a / s ^ 2)) = dualG' a s := by
    unfold dualG' dualG
    rw [Real.rpow_sub hs (-(1 / 2 : ℝ)) 1, Real.rpow_one]
    field_simp [hs.ne'] <;> ring
  rwa [heq] at hmul

private lemma hasDerivAt_dualG' {a s : ℝ} (hs : 0 < s) :
    HasDerivAt (dualG' a) (dualG'' a s) s := by
  have hd1_raw : HasDerivAt (fun x : ℝ => a / x ^ 2)
      ((0 * s ^ 2 - a * ((2 : ℕ) * s ^ (2 - 1))) / (s ^ 2) ^ 2) s :=
    (hasDerivAt_const s a).fun_div (hasDerivAt_pow 2 s) (pow_ne_zero 2 hs.ne')
  have hd1 : HasDerivAt (fun x : ℝ => a / x ^ 2) (-2 * a / s ^ 3) s := by
    have heq : (0 * s ^ 2 - a * ((2 : ℕ) * s ^ (2 - 1))) / (s ^ 2) ^ 2 = -2 * a / s ^ 3 := by
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [hs.ne'] <;> ring
    rwa [heq] at hd1_raw
  have hd2_raw : HasDerivAt (fun x : ℝ => 1 / (2 * x))
      ((0 * (2 * s) - 1 * (2 * 1)) / (2 * s) ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).fun_div
      ((hasDerivAt_id s).const_mul (2 : ℝ)) (mul_ne_zero two_ne_zero hs.ne')
  have hd2 : HasDerivAt (fun x : ℝ => 1 / (2 * x)) (-1 / (2 * s ^ 2)) s := by
    have heq : (0 * (2 * s) - 1 * (2 * 1)) / (2 * s) ^ 2 = -1 / (2 * s ^ 2) := by
      field_simp [hs.ne'] <;> ring
    rwa [heq] at hd2_raw
  have hmul : HasDerivAt (dualG' a)
      ((-2 * a / s ^ 3 - -1 / (2 * s ^ 2)) * dualG a s +
        (a / s ^ 2 - 1 / (2 * s)) * dualG' a s) s :=
    (hd1.fun_sub hd2).fun_mul (hasDerivAt_dualG hs)
  have heq : (-2 * a / s ^ 3 - -1 / (2 * s ^ 2)) * dualG a s +
      (a / s ^ 2 - 1 / (2 * s)) * dualG' a s = dualG'' a s := by
    unfold dualG'' dualG'
    field_simp [hs.ne'] <;> ring
  rwa [heq] at hmul

private noncomputable def dualTerm (a q : ℝ) : ℝ :=
  dualG a (-Real.log q)

private noncomputable def dualTerm' (a q : ℝ) : ℝ :=
  dualG' a (-Real.log q) * (-q⁻¹)

private noncomputable def dualTerm'' (a q : ℝ) : ℝ :=
  (dualG'' a (-Real.log q) + dualG' a (-Real.log q)) / q ^ 2

private lemma hasDerivAt_dualTerm {a q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (dualTerm a) (dualTerm' a q) q := by
  have hs : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hlog : HasDerivAt (fun x : ℝ => -Real.log x) (-q⁻¹) q :=
    (Real.hasDerivAt_log hq0.ne').fun_neg
  change HasDerivAt (dualG a ∘ fun x : ℝ => -Real.log x) (dualG' a (-Real.log q) * (-q⁻¹)) q
  exact (hasDerivAt_dualG hs).comp q hlog

private lemma hasDerivAt_dualTerm' {a q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (dualTerm' a) (dualTerm'' a q) q := by
  have hs : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hlog : HasDerivAt (fun x : ℝ => -Real.log x) (-q⁻¹) q :=
    (Real.hasDerivAt_log hq0.ne').fun_neg
  have h1 : HasDerivAt (fun x : ℝ => dualG' a (-Real.log x))
      (dualG'' a (-Real.log q) * (-q⁻¹)) q := by
    change HasDerivAt (dualG' a ∘ fun x : ℝ => -Real.log x)
      (dualG'' a (-Real.log q) * (-q⁻¹)) q
    exact (hasDerivAt_dualG' hs).comp q hlog
  have h2 : HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(q ^ 2)⁻¹)) q :=
    (hasDerivAt_inv hq0.ne').fun_neg
  have hmul : HasDerivAt (dualTerm' a)
      (dualG'' a (-Real.log q) * (-q⁻¹) * (-q⁻¹) +
        dualG' a (-Real.log q) * (-(-(q ^ 2)⁻¹))) q :=
    h1.fun_mul h2
  have heq : dualG'' a (-Real.log q) * (-q⁻¹) * (-q⁻¹) +
      dualG' a (-Real.log q) * (-(-(q ^ 2)⁻¹)) = dualTerm'' a q := by
    unfold dualTerm''
    field_simp [hq0.ne'] <;> ring
  rwa [heq] at hmul

private lemma dualTerm''_nonneg {a q : ℝ} (ha : 9 / 4 ≤ a)
    (hq0 : 0 < q) (hq1 : q < 1) (hs_le : -Real.log q ≤ 1 / 2) :
    0 ≤ dualTerm'' a q := by
  set s : ℝ := -Real.log q
  have hs : 0 < s := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hfactor : dualG'' a s + dualG' a s =
      dualG a s / s ^ 4 * (a ^ 2 - 3 * a * s + (a + 3 / 4) * s ^ 2 - 1 / 2 * s ^ 3) := by
    unfold dualG'' dualG'
    field_simp [hs.ne'] <;> ring
  have hpoly : 0 ≤ a ^ 2 - 3 * a * s + (a + 3 / 4) * s ^ 2 - 1 / 2 * s ^ 3 := by
    have h1 : 0 ≤ a * (a - 3 * s) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ s ^ 2 * (a + 3 / 4 - 1 / 2 * s) := mul_nonneg (sq_nonneg s) (by linarith)
    have heq : a ^ 2 - 3 * a * s + (a + 3 / 4) * s ^ 2 - 1 / 2 * s ^ 3 =
        a * (a - 3 * s) + s ^ 2 * (a + 3 / 4 - 1 / 2 * s) := by ring
    linarith
  have hg_nn : 0 ≤ dualG a s := mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
  unfold dualTerm''
  rw [show -Real.log q = s from rfl, hfactor]
  exact div_nonneg (mul_nonneg (div_nonneg hg_nn (pow_nonneg hs.le 4)) hpoly) (sq_nonneg q)

private lemma dualTerm_convex {a : ℝ} (ha : 9 / 4 ≤ a) :
    ConvexOn ℝ (Ico (Real.exp (-(1 / 2 : ℝ))) 1) (dualTerm a) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := dualTerm' a) (f'' := dualTerm'' a)
    Set.ordConnected_Ico.convex ?_ ?_ ?_ ?_
  · intro q hq
    exact (hasDerivAt_dualTerm ((Real.exp_pos _).trans_le hq.1) hq.2).continuousAt.continuousWithinAt
  · intro q hq
    rw [interior_Ico] at hq
    exact (hasDerivAt_dualTerm ((Real.exp_pos _).trans hq.1) hq.2).hasDerivWithinAt
  · intro q hq
    rw [interior_Ico] at hq
    exact (hasDerivAt_dualTerm' ((Real.exp_pos _).trans hq.1) hq.2).hasDerivWithinAt
  · intro q hq
    rw [interior_Ico] at hq
    have hq0 : 0 < q := (Real.exp_pos _).trans hq.1
    have hlog : -(1 / 2 : ℝ) ≤ Real.log q := (Real.le_log_iff_exp_le hq0).mpr hq.1.le
    exact dualTerm''_nonneg ha hq0 hq.2 (by linarith)

private lemma theta_convex_right :
    ConvexOn ℝ (Ico (Real.exp (-(1 / 2 : ℝ))) 1) OMA.S_mo_89413.theta := by
  let coeff : ℕ → ℝ := fun m => Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2 / 4
  have hcvx : ∀ m : ℕ, ConvexOn ℝ (Ico (Real.exp (-(1 / 2 : ℝ))) 1) (dualTerm (coeff m)) := by
    intro m
    refine dualTerm_convex ?_
    dsimp [coeff]
    have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hm1 : (1 : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    nlinarith
  have hsum : ∀ q ∈ Ico (Real.exp (-(1 / 2 : ℝ))) 1,
      Summable (fun m : ℕ => dualTerm (coeff m) q) := by
    intro q hq
    have hq0 : 0 < q := (Real.exp_pos _).trans_le hq.1
    have hs : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq.2)
    have hd : 0 < Real.pi ^ 2 / (4 * (-Real.log q)) := by positivity
    have hbase := (summable_exp_neg_mul_nat_sq hd).comp_injective
      (show Function.Injective (fun m : ℕ => 2 * m + 1) from
        fun x y h => by dsimp only at h; omega)
    have hmul := hbase.mul_left ((-Real.log q) ^ (-(1 / 2 : ℝ)))
    refine hmul.congr (fun m => ?_)
    dsimp [dualTerm, dualG, coeff, Function.comp_def]
    congr 1
    congr 1
    push_cast
    field_simp [hs.ne'] <;> ring
  have htsum_cvx : ConvexOn ℝ (Ico (Real.exp (-(1 / 2 : ℝ))) 1)
      (fun q => ∑' m : ℕ, dualTerm (coeff m) q) :=
    convexOn_tsum Set.ordConnected_Ico.convex hcvx hsum
  have hscaled := htsum_cvx.smul (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt Real.pi)
  refine hscaled.congr (fun q hq => ?_)
  have hq0 : 0 < q := (Real.exp_pos _).trans_le hq.1
  have hs : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq.2)
  have hsqrt : Real.sqrt (Real.pi / (-Real.log q)) =
      Real.sqrt Real.pi * (-Real.log q) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow (-Real.log q),
      div_eq_mul_inv, ← Real.rpow_neg hs.le]
  rw [theta_eq_poisson hq0 hq.2, hsqrt]
  simp only [smul_eq_mul]
  rw [show 2 * (Real.sqrt Real.pi * (-Real.log q) ^ (-(1 / 2 : ℝ))) *
        (∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * (-Real.log q)))) =
      (2 * Real.sqrt Real.pi) * ((-Real.log q) ^ (-(1 / 2 : ℝ)) *
        (∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * (-Real.log q)))))
    by ring]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr (fun m => ?_)
  dsimp [dualTerm, dualG, coeff]
  congr 1
  congr 1
  field_simp [hs.ne'] <;> ring

/-! ## Overlap and Limit at q = 1 -/

private lemma exp_neg_half_lt : Real.exp (-(1 / 2 : ℝ)) < 63 / 100 := by
  have hsq : Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) = Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  have hlt : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
  by_contra h
  push_neg at h
  have hge : (63 / 100 : ℝ) * (63 / 100) ≤
      Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) :=
    mul_self_le_mul_self (by norm_num) h
  linarith

private lemma tendsto_theta_one_left :
    Tendsto OMA.S_mo_89413.theta (𝓝[<] 1) (𝓝 (OMA.S_mo_89413.theta 1)) := by
  have h1 : OMA.S_mo_89413.theta 1 = 0 := by simp [OMA.S_mo_89413.theta]
  rw [h1]
  have hneglog_nhds : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun q : ℝ => -Real.log q) 1 :=
      (Real.continuousAt_log one_ne_zero).neg
    have hval : -Real.log (1 : ℝ) = 0 := by simp
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hneglog_gt : Tendsto (fun q : ℝ => -Real.log q) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hneglog_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with q hq
    exact neg_pos.mpr (Real.log_neg hq.1 hq.2)
  have hinv_top : Tendsto (fun q : ℝ => (-Real.log q)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hneglog_gt
  have hdecay : Tendsto
      (fun q : ℝ => (-Real.log q)⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-1 * (-Real.log q)⁻¹))
      (𝓝[<] 1) (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) 1 one_pos).comp hinv_top
  have hupper : Tendsto
      (fun q : ℝ => (4 * Real.sqrt Real.pi) *
        ((-Real.log q)⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-1 * (-Real.log q)⁻¹)))
      (𝓝[<] 1) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hdecay
  have hexp_lt_one : Real.exp (-(1 / 2 : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT hexp_lt_one] with q hq
    have hq0 : 0 < q := (Real.exp_pos _).trans hq.1
    rw [theta_eq_poisson hq0 hq.2]
    exact mul_nonneg (by positivity) (tsum_nonneg fun m => (Real.exp_pos _).le)
  · filter_upwards [Ioo_mem_nhdsLT hexp_lt_one] with q hq
    have hq0 : 0 < q := (Real.exp_pos _).trans hq.1
    set s : ℝ := -Real.log q
    have hs : 0 < s := neg_pos.mpr (Real.log_neg hq0 hq.2)
    have hlog : -(1 / 2 : ℝ) < Real.log q := (Real.lt_log_iff_exp_lt hq0).mpr hq.1
    have hs_lt : s < 1 / 2 := by linarith
    have hr_exp_lt : -2 / s < -1 := by
      rw [div_lt_iff₀ hs]
      linarith
    set r : ℝ := Real.exp (-2 / s)
    have hr0 : 0 ≤ r := (Real.exp_pos _).le
    have hr_half : r < 1 / 2 := (Real.exp_lt_exp.mpr hr_exp_lt).trans Real.exp_neg_one_lt_half
    have hr1 : r < 1 := hr_half.trans (by norm_num)
    have hgeom : HasSum (fun m : ℕ => Real.exp (-1 / s) * r ^ m)
        (Real.exp (-1 / s) * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-1 / s))
    have hterm_le : ∀ m : ℕ,
        Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * s)) ≤
          Real.exp (-1 / s) * r ^ m := by
      intro m
      have hrhs_eq : Real.exp (-1 / s) * r ^ m = Real.exp (-(2 * (m : ℝ) + 1) / s) := by
        dsimp [r]
        rw [← Real.rpow_natCast, ← Real.exp_mul, ← Real.exp_add]
        congr 1
        field_simp [hs.ne'] <;> ring
      rw [hrhs_eq]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ hs (by positivity : (0 : ℝ) < 4 * s)]
      have hpi : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hm1 : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hmsq : 2 * (m : ℝ) + 1 ≤ (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
      have hprod : 4 * (2 * (m : ℝ) + 1) ≤ Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    have hsum_lhs : Summable
        (fun m : ℕ => Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * s))) :=
      Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) hterm_le hgeom.summable
    have htsum_le : (∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * s))) ≤
        Real.exp (-1 / s) * (1 - r)⁻¹ := by
      rw [← hgeom.tsum_eq]
      exact hsum_lhs.tsum_le_tsum hterm_le hgeom.summable
    have hinv_le : (1 - r)⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ (by linarith)]
      linarith
    have hsum_le2 : (∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * s))) ≤
        2 * Real.exp (-1 * s⁻¹) := by
      calc
        _ ≤ Real.exp (-1 / s) * (1 - r)⁻¹ := htsum_le
        _ ≤ Real.exp (-1 / s) * 2 := mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le
        _ = 2 * Real.exp (-1 * s⁻¹) := by rw [div_eq_mul_inv, mul_comm]
    rw [theta_eq_poisson hq0 hq.2]
    have hsqrt_eq : Real.sqrt (Real.pi / s) = Real.sqrt Real.pi * s⁻¹ ^ (1 / 2 : ℝ) := by
      rw [div_eq_mul_inv, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_eq_rpow s⁻¹]
    calc
      2 * Real.sqrt (Real.pi / s) *
          ∑' m : ℕ, Real.exp (-(Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2) / (4 * s))
        ≤ 2 * Real.sqrt (Real.pi / s) * (2 * Real.exp (-1 * s⁻¹)) :=
          mul_le_mul_of_nonneg_left hsum_le2 (by positivity)
      _ = (4 * Real.sqrt Real.pi) * (s⁻¹ ^ (1 / 2 : ℝ) * Real.exp (-1 * s⁻¹)) := by
          rw [hsqrt_eq]
          ring

end OMA.S_mo_89413_Proof

theorem OMA.solution : type_of% @OMA.S_mo_89413.main := by
  have hIco : ConvexOn ℝ (Set.Ico (0 : ℝ) 1) OMA.S_mo_89413.theta :=
    OMA.S_mo_89413_Proof.convexOn_Ico_of_overlap
      (Real.exp_pos _)
      OMA.S_mo_89413_Proof.exp_neg_half_lt
      (by norm_num)
      OMA.S_mo_89413_Proof.theta_convex_left
      OMA.S_mo_89413_Proof.theta_convex_right
  exact OMA.S_mo_89413_Proof.convexOn_Icc_of_Ico_tendsto
    hIco OMA.S_mo_89413_Proof.tendsto_theta_one_left
