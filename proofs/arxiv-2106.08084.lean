import OMAStatements.S_arxiv_2106_08084

/-!
Bonafini, Medina et Schmitzer, arXiv:2106.08084, appendice C.
La différentiation de Lebesgue sur les boules centrées s'applique au
prolongement par zéro. Les indicatrices normalisées des ensembles E_n sont
supportées dans ces boules et majorées par l'inverse de leur volume, à une
constante uniforme près.
-/
open Filter MeasureTheory Metric Set
open scoped Topology
open OMA.S_arxiv_2106_08084

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_08084.main := by
  intro d f hf
  classical
  have hm : MeasurableSet (cube d) := by
    change MeasurableSet {x : Space d | ∀ i, x i ∈ Icc (0:ℝ) 1}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_Icc.preimage (by fun_prop)
  let F := (cube d).indicator f
  have hint : Integrable F := hf.integrable_indicator hm
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume)
    hint.locallyIntegrable 0
  filter_upwards [ae_restrict_of_ae hdiff, ae_restrict_mem (μ := volume) hm] with x hx hxc
  have hball : Tendsto (fun r : ℝ => ⨍ y in closedBall x r, ‖F y-F x‖) (𝓝[>] 0) (𝓝 0) := by
    apply hx (fun _ => x) id tendsto_id
    simp
  refine ⟨hball, ?_⟩
  rintro E hE ⟨a,r,ha,hr,h⟩
  have hright : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun n => (h n).1⟩
  let B (n : ℕ) := closedBall x (r n)
  have hsub (n : ℕ) : E n ⊆ B n := (h n).2.1.trans ball_subset_closedBall
  have hB (n : ℕ) : volume.real (B n) = volume.real (ball x (r n)) :=
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x (r n)
  have hb (n : ℕ) : 0 < volume.real (B n) := by
    rw [hB,measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ (h n).1).ne' measure_ball_lt_top.ne
  have hratio (n : ℕ) : a * volume.real (B n) ≤ volume.real (E n) := by
    simpa only [hB] using (h n).2.2
  have hvol (n : ℕ) : 0 < volume.real (E n) := (mul_pos ha (hb n)).trans_le (hratio n)
  let g (n : ℕ) := (E n).indicator (fun _ => (volume.real (E n))⁻¹)
  have hmass (n : ℕ) : (∫ y, g n y) = 1 := by
    rw [show (∫ y, g n y) = ∫ y in E n, (volume.real (E n))⁻¹ by
      exact integral_indicator (hE n).1]
    simp [(hvol n).ne']
  have hlim := tendsto_integral_smul_of_tendsto_average_norm_sub (g := g) a⁻¹
    (hball.comp hright) (Eventually.of_forall fun _ => hint.integrableOn)
    (by simpa only [hmass] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
    (Eventually.of_forall fun n =>
      (Set.support_indicator_subset : Function.support (g n) ⊆ E n).trans (hsub n))
    (by
      apply Eventually.of_forall
      intro n y
      by_cases hy : y ∈ E n
      · simp only [g, Set.indicator_of_mem hy, abs_of_nonneg (inv_nonneg.mpr (hvol n).le)]
        change (volume.real (E n))⁻¹ ≤ a⁻¹ / volume.real (B n)
        rw [div_eq_mul_inv, ← mul_inv]
        exact inv_anti₀ (mul_pos ha (hb n)) (hratio n)
      · simp [g, hy, div_nonneg (inv_nonneg.mpr ha.le) (hb n).le, B])
  have heq (n : ℕ) : (∫ y, g n y • F y) = ⨍ y in E n, f y := by
    calc
      _ = ∫ y, (E n).indicator (fun z => (volume.real (E n))⁻¹ • f z) y := by
        congr 1
        funext y
        by_cases hy : y ∈ E n
        · simp [g,F,hy,(hE n).2 hy]
        · simp [g,hy]
      _ = _ := by rw [integral_indicator (hE n).1, integral_smul, setAverage_eq]
  simpa only [heq, F, Set.indicator_of_mem hxc] using hlim
