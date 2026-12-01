import OMAStatements.S_mo_375255
import Mathlib

open OMA.S_mo_375255

private lemma thomae_rat (q : ℚ) : thomae (q : ℝ) = (1 : ℝ) / q.den := by
  unfold thomae
  have h : ∃ r : ℚ, (r : ℝ) = (q : ℝ) := ⟨q, rfl⟩
  rw [dif_pos h]
  have heq : Classical.choose h = q := Rat.cast_injective (Classical.choose_spec h)
  rw [heq]

private lemma thomae_of_not_rat {x : ℝ} (hx : x ∉ ratSet) : thomae x = 0 := by
  unfold thomae
  have h : ¬ ∃ q : ℚ, (q : ℝ) = x := hx
  rw [dif_neg h]

private lemma thomae_nonneg (x : ℝ) : 0 ≤ thomae x := by
  by_cases hx : x ∈ ratSet
  · rcases hx with ⟨q, rfl⟩
    rw [thomae_rat]
    positivity
  · rw [thomae_of_not_rat hx]

private lemma thomae_le_one (x : ℝ) : thomae x ≤ 1 := by
  by_cases hx : x ∈ ratSet
  · rcases hx with ⟨q, rfl⟩
    rw [thomae_rat]
    have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    rw [div_le_one (by positivity)]
    exact hden
  · rw [thomae_of_not_rat hx]
    norm_num

private lemma thomae_pos_of_rat {x : ℝ} (hx : x ∈ ratSet) : 0 < thomae x := by
  rcases hx with ⟨q, rfl⟩
  rw [thomae_rat]
  have hden : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  positivity

private lemma continuousAt_thomae_of_not_rat {y : ℝ} (hy : y ∉ ratSet) :
    ContinuousAt thomae y := by
  classical
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨M, hM⟩ := exists_nat_gt (|y| + 1)
  let F : Finset ℝ :=
    ((Finset.Icc (-(M * N : ℤ)) (M * N : ℤ)) ×ˢ (Finset.Icc 1 N)).image
      (fun p => (p.1 : ℝ) / (p.2 : ℝ))
  have hF_rat : ∀ r ∈ F, r ∈ ratSet := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨a, b⟩, _, rfl⟩
    refine ⟨(a : ℚ) / (b : ℚ), ?_⟩
    push_cast
    rfl
  let δ : ℝ := if hF : F.Nonempty then min 1 (F.inf' hF (fun r => |r - y|)) else 1
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    split_ifs with hF
    · refine lt_min zero_lt_one ?_
      rw [Finset.lt_inf'_iff]
      intro r hr
      have hry : r ≠ y := fun h => hy (h ▸ hF_rat r hr)
      exact abs_pos.mpr (sub_ne_zero.mpr hry)
    · exact zero_lt_one
  have hδ_le_one : δ ≤ 1 := by
    dsimp [δ]
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨δ, hδ_pos, fun x hx => ?_⟩
  rw [thomae_of_not_rat hy, Real.dist_eq, sub_zero, abs_of_nonneg (thomae_nonneg x)]
  by_cases hxr : x ∈ ratSet
  · rcases hxr with ⟨q, rfl⟩
    rw [thomae_rat]
    have hq_dist : |(q : ℝ) - y| < δ := by rwa [Real.dist_eq] at hx
    have hq_dist1 : |(q : ℝ) - y| < 1 := lt_of_lt_of_le hq_dist hδ_le_one
    have hden_gt : N < q.den := by
      by_contra hle
      have hle' : q.den ≤ N := Nat.le_of_not_lt hle
      have hq_abs : |(q : ℝ)| < M := by
        have h1 : |(q : ℝ)| - |y| ≤ |(q : ℝ) - y| := abs_sub_abs_le_abs_sub (q : ℝ) y
        linarith
      have hden_pos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
      have hnum_abs : |(q.num : ℝ)| < (M : ℝ) * (N : ℝ) := by
        have hcast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
        have h1 : |(q.num : ℝ)| = |(q : ℝ)| * (q.den : ℝ) := by
          rw [hcast, abs_div, abs_of_pos hden_pos, div_mul_cancel₀ _ (ne_of_gt hden_pos)]
        have hden_le : (q.den : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle'
        rw [h1]
        calc |(q : ℝ)| * (q.den : ℝ)
            < (M : ℝ) * (q.den : ℝ) := mul_lt_mul_of_pos_right hq_abs hden_pos
          _ ≤ (M : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg M)
      have hnum_abs_int : |q.num| ≤ (M * N : ℤ) := by
        have h1 : ((|q.num| : ℤ) : ℝ) ≤ ((M * N : ℤ) : ℝ) := by
          rw [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          exact le_of_lt hnum_abs
        exact Int.cast_le.mp h1
      have hmem_pair : (q.num, q.den) ∈
          (Finset.Icc (-(M * N : ℤ)) (M * N : ℤ)) ×ˢ (Finset.Icc 1 N) := by
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rw [Finset.mem_Icc]
          exact abs_le.mp hnum_abs_int
        · rw [Finset.mem_Icc]
          exact ⟨q.den_pos, hle'⟩
      have hmem_F : (q : ℝ) ∈ F := by
        refine Finset.mem_image.mpr ⟨(q.num, q.den), hmem_pair, ?_⟩
        exact (Rat.cast_def q).symm
      have hF_ne : F.Nonempty := ⟨(q : ℝ), hmem_F⟩
      have hle_dist : δ ≤ |(q : ℝ) - y| := by
        dsimp [δ]
        rw [dif_pos hF_ne]
        exact le_trans (min_le_right _ _) (Finset.inf'_le _ hmem_F)
      linarith
    have hden_gt_real : (N : ℝ) < (q.den : ℝ) := by exact_mod_cast hden_gt
    have hN_pos : (0 : ℝ) < N := lt_trans (by positivity) hN
    have hden_pos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have h1 : 1 / (q.den : ℝ) < 1 / (N : ℝ) := one_div_lt_one_div_of_lt hN_pos hden_gt_real
    have h2 : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hN_pos]
      have h3 := (div_lt_iff₀ hε).mp hN
      linarith
    exact lt_trans h1 h2
  · rw [thomae_of_not_rat hxr]
    exact hε

private lemma exists_rat_in_unitInterval_near {x : ℝ} (hx : x ∈ unitIntervalSet)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x' ∈ unitIntervalSet, x' ∈ ratSet ∧ |x' - x| < δ := by
  rcases hx with ⟨hx0, hx1⟩
  by_cases hlt : x < 1
  · have hlt' : x < min 1 (x + δ) := lt_min hlt (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
    refine ⟨(q : ℝ), ⟨by linarith, le_trans (le_of_lt hq2) (min_le_left _ _)⟩, ⟨q, rfl⟩, ?_⟩
    have hq3 : (q : ℝ) < x + δ := lt_of_lt_of_le hq2 (min_le_right _ _)
    rw [abs_lt]
    constructor <;> linarith
  · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hlt)
    subst hx_eq
    have hlt' : max 0 (1 - δ) < (1 : ℝ) := max_lt zero_lt_one (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
    refine ⟨(q : ℝ), ⟨le_trans (le_max_left _ _) (le_of_lt hq1), le_of_lt hq2⟩, ⟨q, rfl⟩, ?_⟩
    have hq3 : 1 - δ < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    rw [abs_lt]
    constructor <;> linarith

private lemma exists_irrat_in_unitInterval_near {x : ℝ} (hx : x ∈ unitIntervalSet)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ x' ∈ unitIntervalSet, x' ∉ ratSet ∧ |x' - x| < δ := by
  rcases hx with ⟨hx0, hx1⟩
  by_cases hlt : x < 1
  · have hlt' : x < min 1 (x + δ) := lt_min hlt (by linarith)
    obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn hlt'
    refine ⟨r, ⟨by linarith, le_trans (le_of_lt hr2) (min_le_left _ _)⟩, hr, ?_⟩
    have hr3 : r < x + δ := lt_of_lt_of_le hr2 (min_le_right _ _)
    rw [abs_lt]
    constructor <;> linarith
  · have hx_eq : x = 1 := le_antisymm hx1 (not_lt.mp hlt)
    subst hx_eq
    have hlt' : max 0 (1 - δ) < (1 : ℝ) := max_lt zero_lt_one (by linarith)
    obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn hlt'
    refine ⟨r, ⟨le_trans (le_max_left _ _) (le_of_lt hr1), le_of_lt hr2⟩, hr, ?_⟩
    have hr3 : 1 - δ < r := lt_of_le_of_lt (le_max_right _ _) hr1
    rw [abs_lt]
    constructor <;> linarith

private lemma continuousWithinAt_thomaeSpivak_of_snd_not_rat {p : ℝ × ℝ}
    (hy : p.2 ∉ ratSet) :
    ContinuousWithinAt thomaeSpivak unitSquare p := by
  have hcont : ContinuousAt thomae p.2 := continuousAt_thomae_of_not_rat hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ, hδ, fun p' _ hp' => ?_⟩
  have hy_dist : dist p'.2 p.2 < δ := by
    rw [Prod.dist_eq] at hp'
    exact lt_of_le_of_lt (le_max_right _ _) hp'
  have hth : dist (thomae p'.2) (thomae p.2) < ε := hδ_prop hy_dist
  rw [thomae_of_not_rat hy, Real.dist_eq, sub_zero, abs_of_nonneg (thomae_nonneg p'.2)] at hth
  have hp0 : thomaeSpivak p = 0 := by
    unfold thomaeSpivak
    split_ifs
    · exact thomae_of_not_rat hy
    · rfl
  rw [hp0, Real.dist_eq, sub_zero]
  unfold thomaeSpivak
  split_ifs
  · rwa [abs_of_nonneg (thomae_nonneg p'.2)]
  · simpa using hε

private lemma not_continuousWithinAt_thomaeSpivak_of_snd_rat {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) (hy : p.2 ∈ ratSet) :
    ¬ ContinuousWithinAt thomaeSpivak unitSquare p := by
  intro hcont
  have hpos : 0 < thomae p.2 := thomae_pos_of_rat hy
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hcont (thomae p.2 / 2) (by linarith)
  by_cases hx : p.1 ∈ ratSet
  · obtain ⟨x', hx'_mem, hx'_irrat, hx'_dist⟩ :=
      exists_irrat_in_unitInterval_near hp.1 hδ
    have hp'_mem : (x', p.2) ∈ unitSquare := ⟨hx'_mem, hp.2⟩
    have hp'_dist : dist (x', p.2) p < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hx'_dist hδ
    have hlt := hδ_prop hp'_mem hp'_dist
    have hf' : thomaeSpivak (x', p.2) = 0 := by
      unfold thomaeSpivak
      exact if_neg hx'_irrat
    have hf : thomaeSpivak p = thomae p.2 := by
      unfold thomaeSpivak
      exact if_pos hx
    rw [hf', hf, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hlt
    linarith
  · obtain ⟨x', hx'_mem, hx'_rat, hx'_dist⟩ :=
      exists_rat_in_unitInterval_near hp.1 hδ
    have hp'_mem : (x', p.2) ∈ unitSquare := ⟨hx'_mem, hp.2⟩
    have hp'_dist : dist (x', p.2) p < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hx'_dist hδ
    have hlt := hδ_prop hp'_mem hp'_dist
    have hf' : thomaeSpivak (x', p.2) = thomae p.2 := by
      unfold thomaeSpivak
      exact if_pos hx'_rat
    have hf : thomaeSpivak p = 0 := by
      unfold thomaeSpivak
      exact if_neg hx
    rw [hf', hf, Real.dist_eq, sub_zero, abs_of_pos hpos] at hlt
    linarith

private lemma continuousWithinAt_thomaeProd_of_fst_not_rat {p : ℝ × ℝ}
    (hx : p.1 ∉ ratSet) :
    ContinuousWithinAt thomaeProd unitSquare p := by
  have hcont : ContinuousAt thomae p.1 := continuousAt_thomae_of_not_rat hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ, hδ, fun p' _ hp' => ?_⟩
  have hx_dist : dist p'.1 p.1 < δ := by
    rw [Prod.dist_eq] at hp'
    exact lt_of_le_of_lt (le_max_left _ _) hp'
  have hth : dist (thomae p'.1) (thomae p.1) < ε := hδ_prop hx_dist
  rw [thomae_of_not_rat hx, Real.dist_eq, sub_zero, abs_of_nonneg (thomae_nonneg p'.1)] at hth
  have hp0 : thomaeProd p = 0 := by
    unfold thomaeProd
    rw [thomae_of_not_rat hx, zero_mul]
  rw [hp0, Real.dist_eq, sub_zero]
  unfold thomaeProd
  rw [abs_of_nonneg (mul_nonneg (thomae_nonneg p'.1) (thomae_nonneg p'.2))]
  calc thomae p'.1 * thomae p'.2
      ≤ thomae p'.1 * 1 := mul_le_mul_of_nonneg_left (thomae_le_one p'.2) (thomae_nonneg p'.1)
    _ = thomae p'.1 := mul_one _
    _ < ε := hth

private lemma continuousWithinAt_thomaeProd_of_snd_not_rat {p : ℝ × ℝ}
    (hy : p.2 ∉ ratSet) :
    ContinuousWithinAt thomaeProd unitSquare p := by
  have hcont : ContinuousAt thomae p.2 := continuousAt_thomae_of_not_rat hy
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousAt_iff.mp hcont ε hε
  refine ⟨δ, hδ, fun p' _ hp' => ?_⟩
  have hy_dist : dist p'.2 p.2 < δ := by
    rw [Prod.dist_eq] at hp'
    exact lt_of_le_of_lt (le_max_right _ _) hp'
  have hth : dist (thomae p'.2) (thomae p.2) < ε := hδ_prop hy_dist
  rw [thomae_of_not_rat hy, Real.dist_eq, sub_zero, abs_of_nonneg (thomae_nonneg p'.2)] at hth
  have hp0 : thomaeProd p = 0 := by
    unfold thomaeProd
    rw [thomae_of_not_rat hy, mul_zero]
  rw [hp0, Real.dist_eq, sub_zero]
  unfold thomaeProd
  rw [abs_of_nonneg (mul_nonneg (thomae_nonneg p'.1) (thomae_nonneg p'.2))]
  calc thomae p'.1 * thomae p'.2
      ≤ 1 * thomae p'.2 := mul_le_mul_of_nonneg_right (thomae_le_one p'.1) (thomae_nonneg p'.2)
    _ = thomae p'.2 := one_mul _
    _ < ε := hth

private lemma not_continuousWithinAt_thomaeProd_of_rat {p : ℝ × ℝ}
    (hp : p ∈ unitSquare) (hx : p.1 ∈ ratSet) (hy : p.2 ∈ ratSet) :
    ¬ ContinuousWithinAt thomaeProd unitSquare p := by
  intro hcont
  have hpos : 0 < thomaeProd p := mul_pos (thomae_pos_of_rat hx) (thomae_pos_of_rat hy)
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp hcont (thomaeProd p / 2) (by linarith)
  obtain ⟨x', hx'_mem, hx'_irrat, hx'_dist⟩ :=
    exists_irrat_in_unitInterval_near hp.1 hδ
  have hp'_mem : (x', p.2) ∈ unitSquare := ⟨hx'_mem, hp.2⟩
  have hp'_dist : dist (x', p.2) p < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    exact max_lt hx'_dist hδ
  have hlt := hδ_prop hp'_mem hp'_dist
  have hf' : thomaeProd (x', p.2) = 0 := by
    unfold thomaeProd
    rw [thomae_of_not_rat hx'_irrat, zero_mul]
  rw [hf', Real.dist_eq, zero_sub, abs_neg, abs_of_pos hpos] at hlt
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_375255.main := by
  have hA :
      {p ∈ unitSquare | ¬ ContinuousWithinAt thomaeSpivak unitSquare p} =
        unitIntervalSet ×ˢ (unitIntervalSet ∩ ratSet) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff, unitSquare]
    constructor
    · rintro ⟨⟨hx, hy⟩, hdisc⟩
      refine ⟨hx, hy, ?_⟩
      by_contra hy_not
      exact hdisc (continuousWithinAt_thomaeSpivak_of_snd_not_rat hy_not)
    · rintro ⟨hx, hy, hy_rat⟩
      exact ⟨⟨hx, hy⟩, not_continuousWithinAt_thomaeSpivak_of_snd_rat ⟨hx, hy⟩ hy_rat⟩
  have hB :
      {p ∈ unitSquare | ¬ ContinuousWithinAt thomaeProd unitSquare p} =
        (unitIntervalSet ∩ ratSet) ×ˢ (unitIntervalSet ∩ ratSet) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff, unitSquare]
    constructor
    · rintro ⟨⟨hx, hy⟩, hdisc⟩
      refine ⟨⟨hx, ?_⟩, ⟨hy, ?_⟩⟩
      · by_contra hx_not
        exact hdisc (continuousWithinAt_thomaeProd_of_fst_not_rat hx_not)
      · by_contra hy_not
        exact hdisc (continuousWithinAt_thomaeProd_of_snd_not_rat hy_not)
    · rintro ⟨⟨hx, hx_rat⟩, ⟨hy, hy_rat⟩⟩
      exact ⟨⟨hx, hy⟩, not_continuousWithinAt_thomaeProd_of_rat ⟨hx, hy⟩ hx_rat hy_rat⟩
  have hrat_zero : MeasureTheory.volume (unitIntervalSet ∩ ratSet) = 0 := by
    have hcount : (unitIntervalSet ∩ ratSet).Countable :=
      (Set.countable_range ((↑) : ℚ → ℝ)).mono Set.inter_subset_right
    exact hcount.measure_zero _
  refine ⟨hA, hB, ?_, ?_⟩
  · rw [hA, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, hrat_zero,
      mul_zero]
  · rw [hB, MeasureTheory.Measure.volume_eq_prod, MeasureTheory.Measure.prod_prod, hrat_zero,
      mul_zero]
