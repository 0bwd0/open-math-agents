import OMAStatements.S_mo_381292
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open OMA.S_mo_381292
theorem OMA.solution : type_of% @OMA.S_mo_381292.main := by
  intro Ω _ P _ n m hn hm α β a b hα hβ ha hb Y hY hind hl
  let q (N : ℕ) (ω : Ω) (i : Fin n) : ℤ := ⌊(N+1 : ℝ)*Y i ω⌋
  have hq (N : ℕ) : Measurable (q N) := by dsimp [q]; fun_prop
  have hv : Continuous (value a b) := by
    unfold value
    apply continuous_finsetProd
    intro j hj
    apply Continuous.rpow_const
    · fun_prop
    · intro x; left; exact ne_of_gt (add_pos_of_pos_of_nonneg (hb j) (le_max_left ..))
  have bound (s : ℝ) : ‖value a b s‖ ≤ ∏ j, (b j)^(-a j) := by
    unfold value
    have hp (j) : 0 ≤ b j + max 0 s := add_nonneg (hb j).le (le_max_left ..)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hp j) _)]
    apply Finset.prod_le_prod (fun j _ => Real.rpow_nonneg (hp j) _)
    intro j _
    apply Real.rpow_le_rpow_of_nonpos (hb j) (by linarith [le_max_left 0 s]) (by linarith [ha j])
  let f (N : ℕ) (z : Fin n → ℤ) := value a b (∑ i, (z i : ℝ)/(N+1))
  have hf (N : ℕ) : Measurable (f N) := measurable_of_countable _
  have hi (N : ℕ) : Integrable (f N) (P.map (q N)) := Integrable.of_bound (hf N).aestronglyMeasurable _ (ae_of_all _ fun z => bound _)
  have mass (N : ℕ) (z : Fin n → ℤ) : (P.map (q N)).real {z} = ∏ i, (gammaMeasure (α i) (β i)⁻¹).real (cell N (z i)) := by
    have pre : q N ⁻¹' {z} = ⋂ i ∈ (Finset.univ : Finset (Fin n)), Y i ⁻¹' cell N (z i) := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, Finset.mem_univ, forall_const]
      rw [funext_iff]
      apply forall_congr'; intro i
      change ⌊(N+1 : ℝ)*Y i ω⌋ = z i ↔ _ ≤ _ ∧ _ < _
      rw [Int.floor_eq_iff]
      have hp : 0 < (N+1 : ℝ) := by positivity
      rw [div_le_iff₀ hp, lt_div_iff₀ hp, mul_comm (Y i ω)]
    simp only [Measure.real, Measure.map_apply (hq N) (measurableSet_singleton _), pre, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) Finset.univ (sets := fun i => cell N (z i)) (fun _ _ => measurableSet_Ico), ENNReal.toReal_prod]
    apply Finset.prod_congr rfl; intro i _; rw [← hl, cell, Measure.map_apply (hY i) measurableSet_Ico]
  have eqn (N : ℕ) : (∫ ω, f N (q N ω) ∂P) = ∑' z, f N z * ∏ i, (gammaMeasure (α i) (β i)⁻¹).real (cell N (z i)) := calc
    _ = ∫ z, f N z ∂P.map (q N) := (integral_map (hq N).aemeasurable (hf N).aestronglyMeasurable).symm
    _ = ∑' z, (P.map (q N)).real {z} • f N z := integral_countable (hi N)
    _ = _ := by apply tsum_congr; intro z; rw [mass, smul_eq_mul, mul_comm]
  change Tendsto (fun N => ∑' z, f N z * ∏ i, (gammaMeasure (α i) (β i)⁻¹).real (cell N (z i))) _ _
  simp_rw [← eqn]
  apply tendsto_integral_of_dominated_convergence (fun _ => ∏ j, (b j)^(-a j)) (fun N => ((hf N).comp (hq N)).aestronglyMeasurable) (integrable_const _) (fun N => ae_of_all _ fun ω => bound _)
  have posY (i) : ∀ᵐ ω ∂P, 0 ≤ Y i ω := by
    apply (ae_map_iff (hY i).aemeasurable (p := fun x => 0 ≤ x) measurableSet_Ici).1
    rw [hl, ae_iff, gammaMeasure]
    change (volume.withDensity (gammaPDF (α i) (β i)⁻¹)) ((Ici (0:ℝ))ᶜ) = 0
    rw [withDensity_apply _ measurableSet_Ici.compl]
    apply setLIntegral_eq_zero measurableSet_Ici.compl
    intro x hx; simp [gammaPDF, gammaPDFReal, show ¬ 0 ≤ x from hx]
  filter_upwards [ae_all_iff.2 posY] with ω hω
  have hs : 0 ≤ ∑ i, Y i ω := Finset.sum_nonneg fun i _ => hω i
  have lim : Tendsto (fun N : ℕ => ∑ i, (q N ω i : ℝ)/(N+1)) atTop (𝓝 (∑ i, Y i ω)) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun N : ℕ => Y i ω - 1/(N+1)) (h := fun _ => Y i ω)
    · simpa using (tendsto_const_nhds (x := Y i ω)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact tendsto_const_nhds
    · intro N; dsimp [q]; apply (le_div_iff₀ (by positivity)).2; rw [sub_mul, div_mul_cancel₀ _ (by positivity)]; nlinarith [Int.lt_floor_add_one ((N+1 : ℝ)*Y i ω)]
    · intro N; dsimp [q]; apply (div_le_iff₀ (by positivity)).2; nlinarith [Int.floor_le ((N+1 : ℝ)*Y i ω)]
  simpa only [f, value, max_eq_right hs, Function.comp_def] using (hv.continuousAt.tendsto.comp lim)
