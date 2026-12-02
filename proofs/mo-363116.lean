import OMAStatements.S_mo_363116
import Mathlib

namespace W237
open MeasureTheory Filter Topology

noncomputable abbrev μ0 : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)

instance finμ0 : IsFiniteMeasure μ0 :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩

noncomputable def NN (x : ℝ) : ℕ := ⌊x⁻¹⌋₊ - 1

lemma NN_meas : Measurable NN :=
  (measurable_from_nat (f := fun m : ℕ => m - 1)).comp measurable_inv.nat_floor

def T (n : ℕ) : Set ℝ := Set.Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))

lemma NN_of_mem {n : ℕ} {x : ℝ} (hx : x ∈ T n) : NN x = n := by
  obtain ⟨h1, h2⟩ := hx
  have hpos : 0 < x := lt_trans (by positivity) h1
  have a1 : (n : ℝ) + 1 ≤ x⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hpos]; simpa [one_div] using h2
  have a2 : x⁻¹ < (n : ℝ) + 2 := by
    rw [inv_lt_comm₀ hpos (by positivity)]; simpa [one_div] using h1
  have : ⌊x⁻¹⌋₊ = n + 1 := by
    rw [Nat.floor_eq_iff (by positivity)]; push_cast; constructor <;> linarith
  simp [NN, this]

lemma T_sub (n : ℕ) : T n ⊆ Set.Icc 0 1 := by
  rintro x ⟨h1, h2⟩
  refine ⟨le_of_lt (lt_trans (by positivity) h1), h2.trans ?_⟩
  rw [div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

lemma T_meas (n : ℕ) : MeasurableSet (T n) := measurableSet_Ioc

lemma μT (n : ℕ) : μ0 (T n) = volume (T n) := by
  rw [Measure.restrict_apply (T_meas n), Set.inter_eq_left.2 (T_sub n)]

lemma μT_pos (n : ℕ) : μ0 (T n) ≠ 0 := by
  rw [μT, T, Real.volume_Ioc, Ne, ENNReal.ofReal_eq_zero, not_le, sub_pos]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

def V (p : ENNReal) [Fact (1 ≤ p)] : Submodule ℝ (Lp ℝ p μ0) where
  carrier := {f | ∃ c : ℕ → ℝ, (f : ℝ → ℝ) =ᵐ[μ0] fun x => c (NN x)}
  add_mem' := by
    rintro f g ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c + d, ?_⟩
    filter_upwards [Lp.coeFn_add f g, hc, hd] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
    rfl
  zero_mem' := ⟨0, by filter_upwards [Lp.coeFn_zero ℝ p μ0] with x h; rw [h]; rfl⟩
  smul_mem' := by
    rintro a f ⟨c, hc⟩
    refine ⟨a • c, ?_⟩
    filter_upwards [Lp.coeFn_smul a f, hc] with x h1 h2
    rw [h1, Pi.smul_apply, h2]
    rfl

lemma ae_lim {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (c : ℕ → ℕ → ℝ)
    (hc : ∀ k, F k =ᵐ[μ0] fun x => c k (NN x))
    (hF : ∀ᵐ x ∂μ0, Tendsto (fun k => F k x) atTop (𝓝 (G x))) :
    G =ᵐ[μ0] fun x => limUnder atTop (fun k => c k (NN x)) := by
  filter_upwards [ae_all_iff.2 hc, hF] with x h1 h2
  simp only [h1] at h2
  exact h2.limUnder_eq.symm

lemma V_closed (p : ENNReal) [Fact (1 ≤ p)] : IsClosed (V p : Set (Lp ℝ p μ0)) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  choose c hc using hu
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  exact ⟨fun n => limUnder atTop (fun k => c (φ k) n), ae_lim (fun k => c (φ k)) (fun k => hc (φ k)) hφ⟩

lemma S_meas (n : ℕ) : MeasurableSet (NN ⁻¹' {n}) := NN_meas (measurableSet_singleton n)

noncomputable def e (p : ENNReal) [Fact (1 ≤ p)] (n : ℕ) : Lp ℝ p μ0 :=
  indicatorConstLp p (S_meas n) (measure_ne_top _ _) (1 : ℝ)

lemma e_coe (p : ENNReal) [Fact (1 ≤ p)] (n : ℕ) :
    ⇑(e p n) =ᵐ[μ0] fun x => if NN x = n then (1 : ℝ) else 0 := by
  unfold e
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := S_meas n) (c := (1 : ℝ))
    (hμs := measure_ne_top μ0 _)] with x hx
  rw [hx]
  by_cases h : NN x = n <;> simp [h]

lemma e_mem (p : ENNReal) [Fact (1 ≤ p)] (n : ℕ) : e p n ∈ V p :=
  ⟨fun m => if m = n then 1 else 0, e_coe p n⟩

lemma sum_coe (p : ENNReal) [Fact (1 ≤ p)] (s : Finset ℕ) (g : ℕ → ℝ) :
    ⇑(∑ i ∈ s, g i • e p i) =ᵐ[μ0]
      fun x => ∑ i ∈ s, g i * (if NN x = i then (1 : ℝ) else 0) := by
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ p μ0] with x h; rw [Finset.sum_empty, h]; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a • e p a) (∑ i ∈ s, g i • e p i),
      Lp.coeFn_smul (g a) (e p a), e_coe p a, ih] with x h1 h2 h3 h4
    rw [Finset.sum_insert ha, h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]

lemma e_li (p : ENNReal) [Fact (1 ≤ p)] :
    LinearIndependent ℝ (fun n => (⟨e p n, e_mem p n⟩ : V p)) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h0 : (∑ i ∈ s, g i • e p i) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum] using this
  have hae := sum_coe p s g
  rw [h0] at hae
  have hz : ∀ᵐ x ∂μ0, ∑ j ∈ s, g j * (if NN x = j then (1 : ℝ) else 0) = 0 := by
    filter_upwards [hae, Lp.coeFn_zero ℝ p μ0] with x h1 h2
    rw [← h1, h2]
    rfl
  by_contra hgi
  have hsub : T i ⊆ {x | ¬ (∑ j ∈ s, g j * (if NN x = j then (1 : ℝ) else 0) = 0)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, NN_of_mem hx]
    simp [Finset.sum_ite_eq, hi, hgi]
  exact μT_pos i (measure_mono_null hsub (ae_iff.1 hz))

lemma V_notfin (p : ENNReal) [Fact (1 ≤ p)] : ¬ FiniteDimensional ℝ (V p) := by
  intro hfin
  have := (e_li p).finite_of_isNoetherian
  exact not_finite ℕ

lemma eLp_le (p : ENNReal) [Fact (1 ≤ p)] (f : Lp ℝ p μ0) (hf : ‖f‖ ≤ 1) :
    eLpNorm f p μ0 ≤ 1 := by
  have hne := Lp.eLpNorm_ne_top f
  rw [Lp.norm_def] at hf
  rwa [← ENNReal.ofReal_toReal hne, ENNReal.ofReal_le_one]

lemma bound (p : ENNReal) [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p ≠ ⊤) (f : Lp ℝ p μ0)
    (hf : ‖f‖ ≤ 1) (c : ℕ → ℝ) (hc : (f : ℝ → ℝ) =ᵐ[μ0] fun x => c (NN x)) (n : ℕ) :
    c n ∈ Metric.closedBall (0 : ℝ) ((μ0 (T n) ^ (1 / p.toReal))⁻¹.toReal) := by
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp1).ne'
  have h1 := eLp_le p f hf
  have h2 : eLpNorm (f : ℝ → ℝ) p (μ0.restrict (T n)) =
      eLpNorm (fun _ : ℝ => c n) p (μ0.restrict (T n)) := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_of_ae (s := T n) hc, ae_restrict_mem (T_meas n)] with x h1 h2
    rw [h1, NN_of_mem h2]
  have h3 : eLpNorm (fun _ : ℝ => c n) p (μ0.restrict (T n)) ≤ 1 :=
    h2 ▸ (eLpNorm_mono_measure _ Measure.restrict_le_self).trans h1
  rw [eLpNorm_const' _ hp0 hpt, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h3
  have ha : μ0 (T n) ^ (1 / p.toReal) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.2 (μT_pos n)) (measure_ne_top _ _)).ne'
  have h4 : ‖c n‖ₑ ≤ (μ0 (T n) ^ (1 / p.toReal))⁻¹ := ENNReal.le_inv_iff_mul_le.2 h3
  rw [mem_closedBall_zero_iff]
  have := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 ha) h4
  simpa using this

lemma cpt (p : ENNReal) [Fact (1 ≤ p)] (hp1 : 1 < p) (hpt : p ≠ ⊤) (f : ℕ → Lp ℝ p μ0)
    (hf : ∀ n, f n ∈ V p ∧ ‖f n‖ ≤ 1) :
    ∃ g ∈ V p, ‖g‖ ≤ 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoInMeasure μ0 (fun n => ⇑(f (φ n))) atTop ⇑g := by
  choose c hc using fun k => (hf k).1
  set K : Set (ℕ → ℝ) := Set.univ.pi fun n =>
    Metric.closedBall (0 : ℝ) ((μ0 (T n) ^ (1 / p.toReal))⁻¹.toReal) with hKdef
  have hK : IsCompact K := isCompact_univ_pi fun n => isCompact_closedBall _ _
  have hcK : ∀ k, c k ∈ K := fun k =>
    Set.mem_univ_pi.2 fun n => bound p hp1 hpt (f k) (hf k).2 (c k) (hc k) n
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hcK
  have hae : ∀ᵐ x ∂μ0, Tendsto (fun k => (f (φ k) : ℝ → ℝ) x) atTop (𝓝 (a (NN x))) := by
    filter_upwards [ae_all_iff.2 hc] with x hx
    simp only [hx]
    exact ((continuous_apply (NN x)).tendsto a).comp hlim
  have hmeas : ∀ k, AEStronglyMeasurable (f (φ k) : ℝ → ℝ) μ0 :=
    fun k => Lp.aestronglyMeasurable _
  have hG : eLpNorm (fun x => a (NN x)) p μ0 ≤ 1 :=
    Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun k => eLp_le p _ (hf (φ k)).2) hmeas hae
  have hGm : MemLp (fun x => a (NN x)) p μ0 :=
    ⟨(measurable_from_nat.comp NN_meas).aestronglyMeasurable, hG.trans_lt ENNReal.one_lt_top⟩
  refine ⟨hGm.toLp _, ⟨a, hGm.coeFn_toLp⟩, ?_, φ, hφ, ?_⟩
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hG)
  · apply tendstoInMeasure_of_tendsto_ae hmeas
    filter_upwards [hae, hGm.coeFn_toLp] with x h1 h2
    rw [h2]
    exact h1

end W237

theorem OMA.solution : type_of% @OMA.S_mo_363116.main := by
  intro p _ hp1 hpt
  exact ⟨W237.V p, W237.V_closed p, W237.V_notfin p, W237.cpt p hp1 hpt⟩
