import OMAStatements.S_mo_118758
import Mathlib

open MeasureTheory Filter Topology

namespace MO118758Aux

lemma negMulLog_le (r t : ℝ) (hr : 0 ≤ r) : Real.negMulLog r ≤ t * r + Real.exp (-1 - t) := by
  rcases hr.eq_or_lt with h | h
  · subst h
    simp only [Real.negMulLog_zero, mul_zero, zero_add]
    exact (Real.exp_pos _).le
  · have hE : 0 < Real.exp (-1 - t) := Real.exp_pos _
    have h1 := Real.log_le_sub_one_of_pos (div_pos hE h)
    rw [Real.log_div hE.ne' h.ne', Real.log_exp] at h1
    have h2 : -t - Real.log r ≤ Real.exp (-1 - t) / r := by linarith
    have h3 : r * (Real.exp (-1 - t) / r) = Real.exp (-1 - t) := by field_simp
    have hmul := mul_le_mul_of_nonneg_left h2 h.le
    rw [h3] at hmul
    simp only [Real.negMulLog]
    nlinarith [hmul]

end MO118758Aux

open MO118758Aux in
theorem OMA.solution : type_of% @OMA.S_mo_118758.main := by
  intro X _ ν _ T hT k a ha hcount _hinf
  set Φ : X → ℕ → Fin k := fun x j => a (T^[j + 1] x) with hΦ
  have hTm : Measurable T := hT.measurable
  have hlev : ∀ (n : ℕ) (i : Fin k), MeasurableSet {x | a (T^[n] x) = i} :=
    fun n i => (ha i).preimage (hTm.iterate n)
  obtain ⟨x₀⟩ : Nonempty X := nonempty_of_isProbabilityMeasure ν
  have hk : 0 < k := Fin.pos (a x₀)
  have hne : (Set.range Φ).Nonempty := ⟨Φ x₀, x₀, rfl⟩
  obtain ⟨e, he⟩ := hcount.exists_eq_range hne
  have hfib : ∀ s : ℕ → Fin k, MeasurableSet {x | Φ x = s} := by
    intro s
    have : {x | Φ x = s} = ⋂ j, {x | a (T^[j + 1] x) = s j} := by
      ext x
      simp [hΦ, funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun j => hlev _ _
  set B : ℕ → Set X := fun N => {x | ∀ m < N, Φ x ≠ e m} with hB
  have hBm : ∀ N, MeasurableSet (B N) := by
    intro N
    have : B N = ⋂ m, ⋂ (_ : m < N), {x | Φ x = e m}ᶜ := by
      ext x
      simp [hB]
    rw [this]
    exact MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hfib _).compl
  have hBanti : Antitone B := by
    intro N N' hNN' x hx m hm
    exact hx m (lt_of_lt_of_le hm hNN')
  have hBinter : (⋂ N, B N) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have : Φ x ∈ Set.range e := he ▸ ⟨x, rfl⟩
    obtain ⟨m, hm⟩ := this
    refine ⟨m + 1, fun h => h m (Nat.lt_succ_self m) hm.symm⟩
  have hBlim : Tendsto (fun N => ν (B N)) atTop (𝓝 0) := by
    have := tendsto_measure_iInter_atTop (μ := ν) (fun N => (hBm N).nullMeasurableSet) hBanti
      ⟨0, measure_ne_top ν _⟩
    rwa [hBinter, measure_empty] at this
  -- cells
  have hcell : ∀ (n : ℕ) (w : Fin n → Fin k),
      MeasurableSet {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i} := by
    intro n w
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => hlev _ _
  have hcell' : ∀ (n : ℕ) (w : Fin n → Fin k),
      MeasurableSet {x : X | ∀ i : Fin n, a (T^[i.val + 1] x) = w i} := by
    intro n w
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => hlev _ _
  have hmeq : ∀ (n : ℕ) (w : Fin n → Fin k),
      ν {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i} =
        ν {x : X | ∀ i : Fin n, a (T^[i.val + 1] x) = w i} := by
    intro n w
    have hpre : T ⁻¹' {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i} =
        {x : X | ∀ i : Fin n, a (T^[i.val + 1] x) = w i} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Function.iterate_succ_apply]
    rw [← hpre]
    exact (hT.measure_preimage (hcell n w).nullMeasurableSet).symm
  have hle1 : ∀ s : Set X, (ν s).toReal ≤ 1 := fun s =>
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)
  set L : ℝ := Real.log k with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hk)
  -- the main bound
  have hbound : ∀ (N n : ℕ),
      (∑ w : Fin n → Fin k,
        Real.negMulLog (ν {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i}).toReal) ≤
        N + (n * L) * (ν (B N)).toReal + 1 := by
    intro N n
    simp_rw [hmeq n]
    set q : (Fin n → Fin k) → ℝ :=
      fun w => (ν {x : X | ∀ i : Fin n, a (T^[i.val + 1] x) = w i}).toReal with hq
    set S : Finset (Fin n → Fin k) :=
      (Finset.range N).image (fun m => fun i : Fin n => e m i.val) with hS
    rw [← Finset.sum_add_sum_compl S]
    have part1 : ∑ w ∈ S, Real.negMulLog (q w) ≤ N := by
      calc ∑ w ∈ S, Real.negMulLog (q w) ≤ ∑ _w ∈ S, (1 : ℝ) := by
            refine Finset.sum_le_sum fun w _ => ?_
            have := negMulLog_le (q w) 0 ENNReal.toReal_nonneg
            have h2 : Real.exp (-1 - 0) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
            linarith
        _ = S.card := by simp
        _ ≤ N := by
            have := Finset.card_image_le (s := Finset.range N)
              (f := fun m => fun i : Fin n => e m i.val)
            rw [Finset.card_range] at this
            exact_mod_cast this
    have hsub : ∀ w ∉ S, {x : X | ∀ i : Fin n, a (T^[i.val + 1] x) = w i} ⊆ B N := by
      intro w hw x hx m hm heq
      apply hw
      refine Finset.mem_image.2 ⟨m, Finset.mem_range.2 hm, funext fun i => ?_⟩
      exact (congrFun heq i.val).symm.trans (hx i)
    have hsumq : ∑ w ∈ Sᶜ, q w ≤ (ν (B N)).toReal := by
      rw [hq, ← ENNReal.toReal_sum (fun w _ => measure_ne_top ν _),
        ← measure_biUnion_finset _ (fun w _ => hcell' n w)]
      · refine ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono ?_)
        refine Set.iUnion₂_subset fun w hw => hsub w ?_
        simpa using hw
      · intro w _ w' _ hne
        exact Set.disjoint_left.2 fun x hx hx' =>
          hne (funext fun i => (hx i).symm.trans (hx' i))
    have hcard : ((Sᶜ).card : ℝ) ≤ (k : ℝ) ^ n := by
      have := Finset.card_le_univ (Sᶜ)
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    have hexp : (k : ℝ) ^ n * Real.exp (-1 - n * L) = Real.exp (-1) := by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      rw [← Real.exp_log hk', ← Real.exp_nat_mul, ← Real.exp_add, ← hL]
      congr 1
      ring
    have part2 : ∑ w ∈ Sᶜ, Real.negMulLog (q w) ≤ (n * L) * (ν (B N)).toReal + 1 := by
      calc ∑ w ∈ Sᶜ, Real.negMulLog (q w)
          ≤ ∑ w ∈ Sᶜ, ((n * L) * q w + Real.exp (-1 - n * L)) :=
            Finset.sum_le_sum fun w _ => negMulLog_le _ _ ENNReal.toReal_nonneg
        _ = (n * L) * ∑ w ∈ Sᶜ, q w + (Sᶜ).card * Real.exp (-1 - n * L) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n * L) * (ν (B N)).toReal + (k : ℝ) ^ n * Real.exp (-1 - n * L) := by
            have hnL : 0 ≤ (n : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hL0
            gcongr
        _ ≤ (n * L) * (ν (B N)).toReal + 1 := by
            rw [hexp]
            have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
            linarith
    linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ ∑ w : Fin n → Fin k,
      Real.negMulLog (ν {x : X | ∀ i : Fin n, a (T^[i.val] x) = w i}).toReal :=
    fun n => Finset.sum_nonneg fun w _ =>
      Real.negMulLog_nonneg ENNReal.toReal_nonneg (hle1 _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / (2 * (L + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hLδ : L * δ < ε / 2 := by
    rw [hδ, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨N₀, hN₀⟩ := (hBlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hδpos))).exists
  have hBδ : (ν (B N₀)).toReal < δ := by
    have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hN₀
    rwa [ENNReal.toReal_ofReal hδpos.le] at this
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (2 * (N₀ + 1) / ε)
  refine ⟨n₁ + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 n₁) hn
    exact_mod_cast this
  have hn' : 2 * (N₀ + 1) / ε < n := by
    have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_trans (Nat.le_succ n₁) hn
    linarith
  rw [div_lt_iff₀ hε] at hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (hnonneg n) hnpos.le),
    div_lt_iff₀ hnpos]
  have hb := hbound N₀ n
  have h1 : (n * L) * (ν (B N₀)).toReal ≤ (n * L) * δ :=
    mul_le_mul_of_nonneg_left hBδ.le (mul_nonneg hnpos.le hL0)
  have h2 : (n : ℝ) * (L * δ) ≤ n * (ε / 2) := mul_le_mul_of_nonneg_left hLδ.le hnpos.le
  nlinarith
