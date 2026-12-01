import OMAStatements.S_mo_196500
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_196500

private noncomputable def u (n : ℕ) : Time := ⟨1 - 1 / ((n : ℝ) + 1), by
  have h : 0 < (n : ℝ) + 1 := by positivity
  constructor
  · apply sub_nonneg.mpr; apply (div_le_iff₀ h).mpr; simp
  · apply sub_le_self; positivity⟩

private lemma um : StrictMono u := by
  apply strictMono_nat_of_lt_succ
  intro n
  change 1 - 1 / ((n : ℝ) + 1) < 1 - 1 / ((↑(n+1) : ℝ) + 1)
  apply sub_lt_sub_left
  apply one_div_lt_one_div_of_lt <;> push_cast <;> first | positivity | linarith

private noncomputable def D (n : ℕ) := inc 1 1 (u n) (u (n+1))
private noncomputable def X (n : ℕ) (x : Path) := D n x ^ 2
private noncomputable def A (n : ℕ) (x : Path) := ((n : ℝ)⁻¹) • ∑ i ∈ Finset.range n, X i x

private lemma limitLaw {μ : Measure Path} {r : ℝ} (hr : 0 ≤ r) (h : BrownianLaw r μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => A n x) atTop (𝓝 (2 + 2*r)) := by
  let v := (1*1 + 2*r*1*1 + 1*1).toNNReal
  have L (i : ℕ) : HasLaw (D i) (gaussianReal 0 v) μ := (h.2 1 1).1 _ _ (um (Nat.lt_succ_self i))
  have I := (h.2 1 1).2 u um
  have sq : Measurable (fun z : ℝ => z^2) := by fun_prop
  have M : MemLp id 2 (gaussianReal 0 v) := by simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2)
  have int : Integrable (X 0) μ := (((L 0).identDistrib HasLaw.id).comp sq).integrable_iff.mpr M.integrable_sq
  have av := strong_law_ae X int (fun i j hij => (I.indepFun hij).comp sq sq) (fun i => ((L i).identDistrib (L 0)).comp sq)
  have E : ∫ x, X 0 x ∂μ = 2 + 2*r := by
    calc
      _ = ∫ z : ℝ, z^2 ∂gaussianReal 0 v := (L 0).integral_comp sq.aestronglyMeasurable
      _ = (v : ℝ) := by
        have hv := variance_id_gaussianReal (μ := 0) (v := v)
        rw [variance_eq_integral measurable_id.aemeasurable] at hv
        simpa [id_def, integral_id_gaussianReal] using hv
      _ = _ := by
        dsimp [v]
        norm_num
        rw [max_eq_left]
        · ring
        · linarith
  rw [← E]
  exact av

theorem OMA.solution : type_of% @OMA.S_mo_196500.main := by
  intro r hr _ μ ν hμ hν
  let S := {x : Path | Tendsto (fun n => A n x) atTop (𝓝 (2 + 2*r))}
  have mA (n : ℕ) : Measurable (A n) := by unfold A X D inc; fun_prop
  refine ⟨S, measurableSet_tendsto _ mA, ?_, ?_⟩
  · have hbad : ∀ᵐ x ∂μ, ¬ Tendsto (fun n => A n x) atTop (𝓝 (2 + 2*r)) := by
      filter_upwards [limitLaw le_rfl hμ] with x hx
      intro hs
      have heq := tendsto_nhds_unique hx hs
      norm_num at heq
      linarith
    simpa only [Set.mem_setOf_eq, not_not] using (ae_iff.mp hbad)
  · exact ae_iff.mp (limitLaw hr.le hν)
