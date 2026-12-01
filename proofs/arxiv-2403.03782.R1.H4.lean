import OMAReductions.R_arxiv_2403_03782_R1

/-! Scalar spectral estimates for the canonical real Stiefel metric. -/

open scoped BigOperators

namespace StiefelSpectral

/-- The mean and support bounds for the squared frequencies suffice when the
multiplier lies above its endpoint secant and the secant is nonincreasing. -/
theorem weighted_secant_lower_bound {ι : Type*} (s : Finset ι)
    (w z : ι → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc 0 2)
    (hmean : ∑ i ∈ s, w i * z i ≤ 1)
    (hend : f 2 ≤ 1)
    (hsec : ∀ u ∈ Set.Icc (0 : ℝ) 2, 1 - (1 - f 2) / 2 * u ≤ f u) :
    (1 + f 2) / 2 ≤ ∑ i ∈ s, w i * f (z i) := by
  have hcoef : 0 ≤ (1 - f 2) / 2 := by linarith
  have hle := mul_le_mul_of_nonneg_left hmean hcoef
  calc
    (1 + f 2) / 2 ≤ (∑ i ∈ s, w i) - (1 - f 2) / 2 * (∑ i ∈ s, w i * z i) := by
      rw [hmass]
      linarith
    _ = ∑ i ∈ s, w i * (1 - (1 - f 2) / 2 * z i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ s, w i * f (z i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsec _ (hz i hi)) (hw i hi)

/-- Concavity gives the required endpoint secant directly. -/
theorem concave_secant {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 2) f)
    (hzero : f 0 = 1) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    1 - (1 - f 2) / 2 * z ≤ f z := by
  have h := hf.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 2)
    (by norm_num : (2 : ℝ) ∈ Set.Icc 0 2)
    (by linarith [hz.2] : 0 ≤ 1 - z / 2) (by linarith [hz.1] : 0 ≤ z / 2) (by ring)
  simp only [smul_eq_mul, hzero, mul_one, mul_zero, zero_add] at h
  rw [show z / 2 * 2 = z by ring] at h
  linarith

theorem positive_of_concave {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc 0 2) (hmean : ∑ i ∈ s, w i * z i ≤ 1)
    (hf : ConcaveOn ℝ (Set.Icc 0 2) f) (hzero : f 0 = 1)
    (hend : f 2 ≤ 1) (hpos : -1 < f 2) :
    0 < (1 + f 2) / 2 ∧ (1 + f 2) / 2 ≤ ∑ i ∈ s, w i * f (z i) := by
  exact ⟨by linarith, weighted_secant_lower_bound s w z f hw hmass hz hmean hend
    (fun _ hu => concave_secant hf hzero hu)⟩

/-- A single Mittag–Leffler term lies below its linear interpolation between 0 and 2. -/
theorem pole_term_chord {a b c z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hpole : 2 * c < b) (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    a * z / (b - c * z) ≤ z / 2 * (a * 2 / (b - c * 2)) := by
  have hden : b - c * 2 ≤ b - c * z := by
    linarith [mul_le_mul_of_nonneg_left hz.2 hc]
  have hpos : 0 < b - c * 2 := by linarith
  calc
    _ ≤ a * z / (b - c * 2) :=
      div_le_div_of_nonneg_left (mul_nonneg ha hz.1) hpos hden
    _ = _ := by ring

/-- Real form of the cotangent Mittag–Leffler expansion on the first positive interval. -/
theorem hasSum_cot_deficit {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => 2 * x ^ 2 / (((n : ℝ) + 1) ^ 2 - x ^ 2))
      (1 - Real.pi * x * Real.cot (Real.pi * x)) := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hmem : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hnr : (n : ℝ) = x := by exact_mod_cast hn
    have h0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have h1 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  have hs : HasSum (cotTerm (x : ℂ))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / (x : ℂ)) := by
    rw [cot_series_rep' hmem]
    exact (summable_cotTerm hmem).hasSum
  apply Complex.hasSum_ofReal.mp
  convert! hs.mul_left (-(x : ℂ)) using 1
  · funext n
    push_cast
    rw [cotTerm_identity hmem]
    rw [show ((n : ℂ) + 1) ^ 2 - (x : ℂ) ^ 2 =
      -(((x : ℂ) + (n + 1)) * ((x : ℂ) - (n + 1))) by ring, div_neg]
    ring
  · push_cast
    field_simp [hxc]
    ring

/-- The continuous value of `y cot y` at the origin is one. -/
noncomputable def regularizedCot (y : ℝ) : ℝ := if y = 0 then 1 else y * Real.cot y

/-- The normalized variable `u` is the squared frequency divided by `π²`. -/
theorem hasSum_normalized_cot_deficit {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => 2 * u / (((n : ℝ) + 1) ^ 2 - u))
      (1 - regularizedCot (Real.pi * Real.sqrt u)) := by
  rcases hu.eq_or_lt with h | h
  · simp [← h, regularizedCot]
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 h
  have hs1 : Real.sqrt u < 1 := by nlinarith [Real.sq_sqrt hu]
  simpa [regularizedCot, (mul_pos Real.pi_pos hs).ne', Real.sq_sqrt hu]
    using hasSum_cot_deficit hs hs1

/-- The actual cotangent multiplier in squared frequency coordinates. -/
noncomputable def multiplier (a z : ℝ) : ℝ := regularizedCot (Real.pi * Real.sqrt (a * z))

/-- Below the first pole, the nonnegative Mittag–Leffler deficit gives an upper bound of one. -/
theorem multiplier_le_one {a z : ℝ} (hu : 0 ≤ a * z) (hu1 : a * z < 1) :
    multiplier a z ≤ 1 := by
  have hs := hasSum_normalized_cot_deficit hu hu1
  have hterm (n : ℕ) : 0 ≤ 2 * (a * z) / (((n : ℝ) + 1) ^ 2 - a * z) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    exact div_nonneg (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])
  have h : 0 ≤ ∑' n : ℕ, 2 * (a * z) / (((n : ℝ) + 1) ^ 2 - a * z) := tsum_nonneg hterm
  rw [hs.tsum_eq] at h
  exact sub_nonneg.mp h

/-- The endpoint chord for the actual regularized cotangent, not an assumed concavity property. -/
theorem cot_multiplier_secant {a z : ℝ} (ha : 0 ≤ a) (hpole : a * 2 < 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    1 - (1 - multiplier a 2) / 2 * z ≤ multiplier a z := by
  have hs := hasSum_normalized_cot_deficit (mul_nonneg ha hz.1)
    ((mul_le_mul_of_nonneg_left hz.2 ha).trans_lt hpole)
  have hendpoint := hasSum_normalized_cot_deficit (show 0 ≤ a * 2 by positivity) hpole
  have hscaled := hendpoint.mul_left (z / 2)
  have hterm (n : ℕ) :
      2 * (a * z) / (((n : ℝ) + 1) ^ 2 - a * z) ≤
      z / 2 * (2 * (a * 2) / (((n : ℝ) + 1) ^ 2 - a * 2)) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hden : 2 * a < ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    simpa only [mul_assoc] using pole_term_chord (show 0 ≤ 2 * a by positivity) ha hden hz
  have h := hs.summable.tsum_le_tsum hterm hscaled.summable
  rw [hs.tsum_eq, hscaled.tsum_eq] at h
  change 1 - multiplier a z ≤ z / 2 * (1 - multiplier a 2) at h
  linarith

/-- Positivity of a finite spectral compression below the first cotangent pole.
Here `a=(t/(2π))²` gives the multiplier `(t√z/2)cot(t√z/2)`. -/
theorem cot_weighted_lower_bound {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hpole : a * 2 < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc 0 2) (hmean : ∑ i ∈ s, w i * z i ≤ 1)
    (hpos : -1 < multiplier a 2) :
    0 < (1 + multiplier a 2) / 2 ∧
      (1 + multiplier a 2) / 2 ≤ ∑ i ∈ s, w i * multiplier a (z i) := by
  refine ⟨by linarith, weighted_secant_lower_bound s w z _ hw hmass hz hmean ?_ ?_⟩
  · exact multiplier_le_one (by positivity) hpole
  · exact fun _ hu => cot_multiplier_secant ha hpole hu

private theorem multiplier_normalized_frequency {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    multiplier ((y / Real.pi) ^ 2 / 2) (2 * v ^ 2) = regularizedCot (y * v) := by
  unfold multiplier
  rw [show (y / Real.pi) ^ 2 / 2 * (2 * v ^ 2) = (y / Real.pi * v) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (div_nonneg hy Real.pi_pos.le) hv)]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- For normalized frequencies in `[0,1]` with mean square at most `1/2`, the
quadratic form is bounded below by the midpoint of the endpoint multipliers. -/
theorem normalized_frequency_lower_bound {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    {y : ℝ} (hy : 0 < y) (hyπ : y < Real.pi) (hpos : -1 < y * Real.cot y)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 1) (hmean : ∑ i ∈ s, w i * v i ^ 2 ≤ 1 / 2) :
    0 < (1 + y * Real.cot y) / 2 ∧
      (1 + y * Real.cot y) / 2 ≤ ∑ i ∈ s, w i * regularizedCot (y * v i) := by
  let a := (y / Real.pi) ^ 2 / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hyq : y / Real.pi < 1 := (div_lt_one Real.pi_pos).2 hyπ
  have hq : 0 < y / Real.pi := div_pos hy Real.pi_pos
  have hpole : a * 2 < 1 := by
    dsimp [a]
    nlinarith [mul_pos (sub_pos.mpr hyq) (show 0 < 1 + y / Real.pi by linarith)]
  have hend : multiplier a 2 = y * Real.cot y := by
    simpa [a, regularizedCot, hy.ne'] using multiplier_normalized_frequency hy.le (v := 1) (by norm_num)
  have hsupport (i : ι) (hi : i ∈ s) : 2 * v i ^ 2 ∈ Set.Icc (0 : ℝ) 2 := by
    refine ⟨by positivity, ?_⟩
    have hsq := pow_le_pow_left₀ (hv i hi).1 (hv i hi).2 2
    nlinarith
  have hdoubled : ∑ i ∈ s, w i * (2 * v i ^ 2) ≤ 1 := by
    calc
      _ = 2 * ∑ i ∈ s, w i * v i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 1 := by linarith
  obtain ⟨h1, h2⟩ := cot_weighted_lower_bound s w (fun i => 2 * v i ^ 2) ha hpole
    hw hmass hsupport hdoubled (by rwa [hend])
  rw [hend] at h1 h2
  refine ⟨h1, h2.trans_eq (Finset.sum_congr rfl fun i hi => ?_)⟩
  rw [multiplier_normalized_frequency hy.le (hv i hi).1]

/-- Strict positivity in normalized frequency notation. -/
theorem positive_cot_weighted {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    {y : ℝ} (hy : 0 < y) (hyπ : y < Real.pi) (hpos : -1 < y * Real.cot y)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 1) (hmean : ∑ i ∈ s, w i * v i ^ 2 ≤ 1 / 2) :
    0 < ∑ i ∈ s, w i * regularizedCot (y * v i) := by
  obtain ⟨h1, h2⟩ := normalized_frequency_lower_bound s w v hy hyπ hpos hw hmass hv hmean
  exact h1.trans_le h2

end StiefelSpectral


theorem OMA.solution : OMA.R_arxiv_2403_03782_R1.H4 := by
  intro d w a y hy hyπ hpos hw hm ha hav
  simpa only [Finset.sum_const_zero, Finset.mem_univ, forall_true_left, StiefelSpectral.regularizedCot]
    using StiefelSpectral.positive_cot_weighted Finset.univ w a hy hyπ hpos
      (fun i _ => hw i) hm (fun i _ => ha i) hav
