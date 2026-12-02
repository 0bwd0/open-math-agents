import OMAStatements.S_mo_120509

open Set MeasureTheory
open scoped ENNReal BigOperators Function

namespace DivergentEntropy

private noncomputable def mass (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n / 4

private noncomputable def height (b : Bool) (n : ℕ) : ℝ :=
  Real.exp (if b then (2 : ℝ) ^ n else -((2 : ℝ) ^ n))

private noncomputable def width (b : Bool) (n : ℕ) : ℝ := mass n / height b n

private lemma mass_nonneg (n : ℕ) : 0 ≤ mass n := by unfold mass; positivity

private lemma height_pos (b : Bool) (n : ℕ) : 0 < height b n := Real.exp_pos _

private lemma width_nonneg (b : Bool) (n : ℕ) : 0 ≤ width b n :=
  div_nonneg (mass_nonneg n) (height_pos b n).le

private noncomputable def edge (b : Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, width b i

private lemma edge_step (b : Bool) (n : ℕ) : edge b (n + 1) = edge b n + width b n :=
  Finset.sum_range_succ _ _

private lemma edge_mono (b : Bool) : Monotone (edge b) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [edge_step]
  exact le_add_of_nonneg_right (width_nonneg b n)

private lemma edge_nonneg (b : Bool) (n : ℕ) : 0 ≤ edge b n :=
  Finset.sum_nonneg fun i _ => width_nonneg b i

private noncomputable def band (b : Bool) (n : ℕ) : Set ℝ :=
  if b then Ioc (edge b n) (edge b (n + 1))
  else Ioc (-edge b (n + 1)) (-edge b n)

private lemma band_meas (b : Bool) (n : ℕ) : MeasurableSet (band b n) := by
  cases b <;> simp [band]

private lemma band_volume (b : Bool) (n : ℕ) :
    volume (band b n) = ENNReal.ofReal (width b n) := by
  cases b <;> simp [band, Real.volume_Ioc, edge_step]

private lemma disjoint_bands (b : Bool) : Pairwise (Disjoint on band b) := by
  intro i j hne
  have ordered (u v : ℕ) (huv : u < v) : Disjoint (band b u) (band b v) := by
    have hh := edge_mono b (Nat.succ_le_of_lt huv)
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    cases b <;> simp only [band, Bool.false_eq_true, if_false, if_true, mem_Ioc] at h₁ h₂ <;> linarith
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ordered i j hij
  · exact (ordered j i hji).symm

private lemma disjoint_branches (i j : ℕ) : Disjoint (band true i) (band false j) := by
  apply Set.disjoint_left.mpr
  intro x h₁ h₂
  simp only [band, Bool.false_eq_true, if_true, if_false, mem_Ioc] at h₁ h₂
  linarith [edge_nonneg true i, edge_nonneg false j]

private noncomputable def densityPart (b : Bool) (x : ℝ) : ℝ≥0∞ :=
  ∑' n, (band b n).indicator (fun _ => ENNReal.ofReal (height b n)) x

private noncomputable def density (x : ℝ) : ℝ≥0∞ :=
  densityPart true x + densityPart false x

private lemma part_meas (b : Bool) : Measurable (densityPart b) := by
  unfold densityPart
  exact Measurable.tsum fun n => measurable_const.indicator (band_meas b n)

private lemma part_on (b : Bool) (n : ℕ) (x : ℝ) (hx : x ∈ band b n) :
    densityPart b x = ENNReal.ofReal (height b n) := by
  unfold densityPart
  rw [tsum_eq_single n]
  · exact Set.indicator_of_mem hx _
  · intro j hj
    exact Set.indicator_of_notMem (fun hxj => (Set.disjoint_left.mp (disjoint_bands b hj)) hxj hx) _

private lemma part_off (b : Bool) (x : ℝ) (hx : ∀ n, x ∉ band b n) :
    densityPart b x = 0 := by
  simp [densityPart, Set.indicator_of_notMem (hx _)]

private lemma density_on (b : Bool) (n : ℕ) (x : ℝ) (hx : x ∈ band b n) :
    density x = ENNReal.ofReal (height b n) := by
  cases b
  · have hcross (i : ℕ) : x ∉ band true i := fun hi =>
      (Set.disjoint_left.mp (disjoint_branches i n)) hi hx
    rw [density, part_off true x hcross, part_on false n x hx, zero_add]
  · have hcross (i : ℕ) : x ∉ band false i := fun hi =>
      (Set.disjoint_left.mp (disjoint_branches n i)) hx hi
    rw [density, part_on true n x hx, part_off false x hcross, add_zero]

private lemma density_finite (x : ℝ) : density x ≠ ∞ := by
  by_cases h : ∃ (b : Bool) (n : ℕ), x ∈ band b n
  · obtain ⟨b, n, hx⟩ := h
    rw [density_on b n x hx]
    exact ENNReal.ofReal_ne_top
  · have ho (b : Bool) (n : ℕ) : x ∉ band b n := fun hx => h ⟨b, n, hx⟩
    rw [density, part_off true x (ho true), part_off false x (ho false), zero_add]
    exact ENNReal.zero_ne_top

private lemma count_mass :
    (∑' n : ℕ, ENNReal.ofReal (mass n)) = ENNReal.ofReal (1 / 2 : ℝ) := by
  have hs : Summable (fun n : ℕ => mass n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).div_const _
  rw [← ENNReal.ofReal_tsum_of_nonneg mass_nonneg hs]
  congr 1
  unfold mass
  rw [tsum_div_const, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma part_integral (b : Bool) : (∫⁻ x : ℝ, densityPart b x) = ENNReal.ofReal (1 / 2 : ℝ) := by
  unfold densityPart
  rw [lintegral_tsum (fun n => (measurable_const.indicator (band_meas b n)).aemeasurable)]
  rw [← count_mass]
  congr 1
  funext n
  rw [lintegral_indicator_const (band_meas b n), band_volume, ← ENNReal.ofReal_mul (height_pos b n).le]
  congr 1
  unfold width
  field_simp [(height_pos b n).ne']

private lemma total_mass : (∫⁻ x : ℝ, density x) = 1 := by
  unfold density
  rw [lintegral_add_left (part_meas true), part_integral, part_integral,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma mass_power (n : ℕ) : mass n * (2 : ℝ) ^ n = 1 / 4 := by
  unfold mass
  rw [div_mul_eq_mul_div, ← mul_pow]
  norm_num

private lemma branch_entropy (b : Bool) (n : ℕ) :
    ∫⁻ x in band b n,
      ENNReal.ofReal ((if b then 1 else -1) * (density x).toReal *
        Real.log ((density x).toReal)) = ENNReal.ofReal (1 / 4 : ℝ) := by
  refine (setLIntegral_congr_fun (band_meas b n)
    (g := fun _ => ENNReal.ofReal (height b n * (2 : ℝ) ^ n)) ?_).trans ?_
  · intro x hx
    dsimp only
    rw [density_on b n x hx, ENNReal.toReal_ofReal (height_pos b n).le]
    cases b <;> simp [height]
  · rw [lintegral_const, Measure.restrict_apply_univ, band_volume,
      ← ENNReal.ofReal_mul (mul_nonneg (height_pos b n).le (pow_nonneg (by norm_num) _))]
    congr 1
    unfold width
    calc
      _ = mass n * (2 : ℝ) ^ n := by field_simp [(height_pos b n).ne']
      _ = _ := mass_power n

private lemma entropy_infinite (b : Bool) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((if b then 1 else -1) * (density x).toReal *
      Real.log ((density x).toReal)) = ∞ := by
  apply top_unique
  calc
    ∞ = ∑' _ : ℕ, ENNReal.ofReal (1 / 4 : ℝ) := by
      symm
      exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
    _ = ∫⁻ x in ⋃ i, band b i,
      ENNReal.ofReal ((if b then 1 else -1) * (density x).toReal *
        Real.log ((density x).toReal)) := by
      rw [lintegral_iUnion (band_meas b) (disjoint_bands b)]
      simp_rw [branch_entropy]
    _ ≤ _ := setLIntegral_le_lintegral _ _

end DivergentEntropy

open DivergentEntropy in
theorem OMA.solution : type_of% @OMA.S_mo_120509.main := by
  let ψ : ℝ → ℝ := fun x => Real.sqrt ((density x).toReal)
  have hm : Measurable density := (part_meas true).add (part_meas false)
  have hsq (x : ℝ) : ψ x ^ 2 = (density x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  refine ⟨ψ, Real.continuous_sqrt.measurable.comp hm.ennreal_toReal,
    fun x => Real.sqrt_nonneg _, ?_, ?_, ?_⟩
  · simpa only [hsq, ENNReal.ofReal_toReal (density_finite _)] using total_mass
  · simp_rw [hsq]
    simpa only [if_false, Bool.false_eq_true, neg_one_mul, neg_mul, one_mul] using entropy_infinite false
  · simp_rw [hsq]
    simpa only [if_true, one_mul] using entropy_infinite true
