import OMAStatements.S_mo_289463
import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_289463
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289463.main) := by
  intro claim
  let p := geometricPMF (p := (1/2 : ℝ)) (by norm_num) (by norm_num)
  let μ := p.toMeasure
  have hp (n : ℕ) : 0 < μ {n} := by
    rw [show μ {n} = p n from p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    change 0 < ENNReal.ofReal (geometricPMFReal (1/2) n)
    apply ENNReal.ofReal_pos.mpr
    norm_num [geometricPMFReal]
  have small : Tendsto (fun n : ℕ => μ {n}) atTop (𝓝 0) := by
    apply ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    rw [show (fun n : ℕ => μ {n}) = p from funext fun n => p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    exact p.tsum_coe_ne_top
  have point {f g : ℕ → ℝ} (h : f =ᵐ[μ] g) (n : ℕ) : f n = g n := by
    by_contra hn
    have hs : {n} ⊆ {i | f i ≠ g i} := by simpa using hn
    exact (hp n).not_ge ((measure_mono hs).trans_eq (ae_iff.mp h))
  let f (n i : ℕ) : ℝ := if i = n then 1 else 0
  have hf (n) : AEStronglyMeasurable (f n) μ := (measurable_of_countable (f n)).aestronglyMeasurable
  let X (n : ℕ) := AEEqFun.mk (f n) (hf n)
  let Y : ℕ →ₘ[μ] ℝ := 0
  have hx (n i : ℕ) : X n i = f n i := point (AEEqFun.coeFn_mk _ _) i
  have hy (i : ℕ) : Y i = 0 := point AEEqFun.coeFn_zero i
  have sub (a : ℝ) (ha : 0 ≤ a) (n : ℕ) : {i | a < |X n i - Y i|} ⊆ {n} := by
    intro i hi
    by_contra hn
    simpa [hx, hy, f, show i ≠ n from hn, not_lt_of_ge ha] using hi
  have conv : ProbConv X Y := by
    intro a ha
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small (fun _ => bot_le) (fun n => measure_mono (sub a ha.le n))
  obtain ⟨m, hm⟩ := claim ℕ μ
  letI := m
  let d (n : ℕ) := dist (X n) Y
  have hd (n : ℕ) : 0 < d n := by
    apply dist_pos.mpr
    intro h
    have eq := congrArg (fun z : ℕ →ₘ[μ] ℝ => z n) h
    simpa [hx, hy, f] using eq
  have lim : Tendsto d atTop (𝓝 0) := (hm X Y).1.mp conv
  let r (n : ℕ) := d n * (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := mul_pos (hd _) (by positivity)
  have lr : Tendsto r atTop (𝓝 0) := by simpa [r] using lim.mul tendsto_one_div_add_atTop_nhds_zero_nat
  have rate : ProbRate X Y r := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (small.eventually_lt_const hε)
    let K := 1 + ∑ j ∈ Finset.range N, (r j)⁻¹
    have hk : 0 < K := by dsimp [K]; positivity
    refine ⟨K, hk, fun n => ?_⟩
    by_cases hn : N ≤ n
    · exact (measure_mono (sub _ (mul_nonneg hk.le (hr n).le) n)).trans_lt (hN n hn)
    · have hb : (r n)⁻¹ ≤ ∑ j ∈ Finset.range N, (r j)⁻¹ := Finset.single_le_sum (fun j _ => (inv_pos.mpr (hr j)).le) (Finset.mem_range.mpr (by omega))
      have hkr : 1 ≤ K * r n := by
        calc
          1 = (r n)⁻¹ * r n := (inv_mul_cancel₀ (hr n).ne').symm
          _ ≤ K * r n := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) (hr n).le
      have he : {i | K * r n < |X n i - Y i|} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro i
        change ¬ K * r n < |X n i - Y i|
        rw [hx, hy]; simp only [sub_zero, f]; split <;> norm_num <;> linarith
      simpa [he] using hε
  obtain ⟨C, _, hC⟩ := ((hm X Y).2 conv r hr lr).mp rate
  obtain ⟨n, hn, hc⟩ := (hC.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop C)).exists
  change d n ≤ C * (d n * (1 / ((n : ℝ) + 1))) at hn
  have H : d n * ((n : ℝ) + 1) ≤ C * d n := by
    apply (le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hn
  nlinarith [hd n, mul_pos (hd n) (sub_pos.mpr hc)]
