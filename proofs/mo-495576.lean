import OMAStatements.S_mo_495576
import Mathlib

open OMA.S_mo_495576
open scoped ContDiff Topology

private def counterA : Set (Fin 1 → ℝ) :=
  (fun x : Fin 1 → ℝ => x 0) ⁻¹'
    insert (0 : ℝ) (Set.range (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)))

private def counterF : (Fin 1 → ℕ) → (Fin 1 → ℝ) → ℝ :=
  fun α x => if α 0 = 1 then x 0 else 0

private lemma counterA_isClosed : IsClosed counterA := by
  have hlim : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact hlim.isCompact_insert_range.isClosed.preimage (continuous_apply 0)

private lemma counterF_smooth (α : Fin 1 → ℕ) : ContDiff ℝ ∞ (counterF α) := by
  unfold counterF
  by_cases h : α 0 = 1
  · simp only [h, ↓reduceIte]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff
  · simp only [h, ↓reduceIte]
    exact contDiff_const

private lemma multiIndexOrder_fin1 (α : Fin 1 → ℕ) : multiIndexOrder α = α 0 := by
  simp [multiIndexOrder]

private lemma multiIndicesLe_one_zero :
    multiIndicesLe 1 0 = {fun _ : Fin 1 => (0 : ℕ)} := by
  ext β
  simp only [multiIndicesLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_singleton, multiIndexOrder_fin1]
  constructor
  · rintro ⟨_, hle⟩
    ext i
    fin_cases i
    simp only [Fin.zero_eta]
    omega
  · rintro rfl
    refine ⟨fun i => ?_, le_rfl⟩
    fin_cases i
    simp

private lemma multiIndicesLe_one_one :
    multiIndicesLe 1 1 = {fun _ : Fin 1 => (0 : ℕ), fun _ : Fin 1 => (1 : ℕ)} := by
  ext β
  simp only [multiIndicesLe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Finset.mem_insert, Finset.mem_singleton, multiIndexOrder_fin1]
  constructor
  · rintro ⟨_, hle⟩
    have h0 : β 0 = 0 ∨ β 0 = 1 := by omega
    rcases h0 with h0 | h0
    · left; ext i; fin_cases i; exact h0
    · right; ext i; fin_cases i; exact h0
  · rintro (rfl | rfl)
    · refine ⟨fun i => ?_, by simp⟩
      fin_cases i; simp
    · refine ⟨fun i => ?_, by simp⟩
      fin_cases i; simp

private lemma norm_sub_fin1 (x y : Fin 1 → ℝ) : ‖x - y‖ = |x 0 - y 0| := by
  rw [Pi.norm_def]
  simp [Real.norm_eq_abs]

private lemma counterA_gap {N : ℕ} {x y : Fin 1 → ℝ} (hx : x ∈ counterA) (hy : y ∈ counterA)
    (hxy : x ≠ y)
    (hlt : ‖x - y‖ < 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2))) :
    |y 0| ≤ 1 / ((N : ℝ) + 1) := by
  rw [norm_sub_fin1] at hlt
  have hne : x 0 ≠ y 0 := by
    intro h
    apply hxy
    ext i
    fin_cases i
    exact h
  rcases hy with hy0 | ⟨k, hk⟩
  · have hy0' : y 0 = 0 := hy0
    rw [hy0', abs_zero]
    positivity
  · have hyk : y 0 = 1 / ((k : ℝ) + 1) := hk.symm
    by_cases hNk : N ≤ k
    · rw [hyk, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hNk 1)
    · exfalso
      have hposk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hposk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hpos_prod : (0 : ℝ) < 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by positivity
      have hδle : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)) ≤
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        apply one_div_le_one_div_of_le (by positivity)
        have h1 : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ N + 1)
        have h2 : (k : ℝ) + 2 ≤ (N : ℝ) + 2 := by exact_mod_cast (by omega : k + 2 ≤ N + 2)
        nlinarith
      rcases hx with hx0 | ⟨j, hj⟩
      · have hx0' : x 0 = 0 := hx0
        rw [hx0', hyk, zero_sub, abs_neg, abs_of_pos (by positivity)] at hlt
        have hle : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 / ((k : ℝ) + 1) := by
          apply one_div_le_one_div_of_le hposk
          nlinarith
        linarith
      · have hxj : x 0 = 1 / ((j : ℝ) + 1) := hj.symm
        have hjk : j ≠ k := by
          rintro rfl
          exact hne (hxj.trans hyk.symm)
        rcases lt_or_gt_of_ne hjk with hlt_jk | hgt_jk
        · have hj1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
          have hposj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
          have hsub : 1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1) ≥
              1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            have hdiff : 1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1) =
                ((k : ℝ) - (j : ℝ)) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) := by
              field_simp
              ring
            rw [hdiff]
            have hnum : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by linarith
            have hden : ((j : ℝ) + 1) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) := by
              nlinarith
            have h1 : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
                1 / (((j : ℝ) + 1) * ((k : ℝ) + 1)) :=
              one_div_le_one_div_of_le (by positivity) hden
            have h2 : 1 / (((j : ℝ) + 1) * ((k : ℝ) + 1)) ≤
                ((k : ℝ) - (j : ℝ)) / (((j : ℝ) + 1) * ((k : ℝ) + 1)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
            linarith
          have habs : |x 0 - y 0| = 1 / ((j : ℝ) + 1) - 1 / ((k : ℝ) + 1) := by
            rw [hxj, hyk, abs_of_pos]
            linarith
          linarith
        · have hk2 : (k : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : k + 2 ≤ j + 1)
          have hle1 : 1 / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 2) :=
            one_div_le_one_div_of_le hposk2 hk2
          have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) =
              1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
            field_simp
            ring
          have hsub : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
              1 / ((k : ℝ) + 1) - 1 / ((j : ℝ) + 1) := by
            linarith
          have habs : |x 0 - y 0| = 1 / ((k : ℝ) + 1) - 1 / ((j : ℝ) + 1) := by
            rw [hxj, hyk, ← abs_neg, neg_sub, abs_of_pos]
            linarith
          linarith

private lemma counterF_whitney : SatisfiesWhitneyCondition 1 counterA counterF := by
  intro K _ hKA α hα ε hε
  rw [multiIndexOrder_fin1] at hα
  have hα0 : α 0 = 0 ∨ α 0 = 1 := by omega
  rcases hα0 with h0 | h1
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨1 / (((N : ℝ) + 1) * ((N : ℝ) + 2)), by positivity, fun x hx y hy hlt => ?_⟩
    have hrem : whitneyRemainder 1 counterF α x y = -(y 0 * (x 0 - y 0)) := by
      unfold whitneyRemainder
      rw [multiIndexOrder_fin1, h0, Nat.sub_zero, multiIndicesLe_one_one]
      have hne01 : (fun _ : Fin 1 => (0 : ℕ)) ≠ (fun _ : Fin 1 => (1 : ℕ)) := by
        intro h
        have := congrFun h 0
        omega
      rw [Finset.sum_pair hne01]
      simp [counterF, multiIndexFact, h0]
    rw [hrem, abs_neg, abs_mul, multiIndexOrder_fin1, h0, Nat.sub_zero, pow_one,
      norm_sub_fin1]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hgap := counterA_gap (hKA hx) (hKA hy) hxy hlt
      have hyε : |y 0| ≤ ε := le_trans hgap (le_of_lt hN)
      exact mul_le_mul_of_nonneg_right hyε (abs_nonneg _)
  · refine ⟨ε, hε, fun x _ y _ hlt => ?_⟩
    have hrem : whitneyRemainder 1 counterF α x y = x 0 - y 0 := by
      unfold whitneyRemainder
      rw [multiIndexOrder_fin1, h1, Nat.sub_self, multiIndicesLe_one_zero]
      simp [counterF, multiIndexFact, h1]
    rw [hrem, multiIndexOrder_fin1, h1, Nat.sub_self, pow_zero, mul_one]
    rw [norm_sub_fin1] at hlt
    exact le_of_lt hlt

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495576.main) := by
  intro hmain
  obtain ⟨g, hg, hderiv⟩ :=
    hmain 1 1 Nat.one_pos counterA counterA_isClosed counterF
      (fun α _ => counterF_smooth α) counterF_whitney
  let φ : ℝ → ℝ := fun t => g (fun _ => t)
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    hg.comp (contDiff_pi.mpr fun _ => contDiff_id)
  have hφ_zero_on : ∀ t : ℝ, (fun _ : Fin 1 => t) ∈ counterA → φ t = 0 := by
    intro t ht
    have h0 := hderiv (fun _ => 0) (by simp [multiIndexOrder]) (fun _ => t) ht
    simpa [partialDeriv, counterF, φ] using h0
  have hφ_deriv_on : ∀ t : ℝ, (fun _ : Fin 1 => t) ∈ counterA → deriv φ t = t := by
    intro t ht
    have h1 := hderiv (fun _ => 1) (by simp [multiIndexOrder]) (fun _ => t) ht
    have hfr : List.finRange 1 = [0] := rfl
    have hupd : (fun s : ℝ => g (Function.update (fun _ : Fin 1 => t) 0 s)) = φ := by
      funext s
      congr 1
      ext i
      fin_cases i
      simp
    simpa [partialDeriv, partialDeriv1, hfr, hupd, counterF] using h1
  have hmem0 : (fun _ : Fin 1 => (0 : ℝ)) ∈ counterA := by
    left; rfl
  have hmemk : ∀ k : ℕ, (fun _ : Fin 1 => (1 : ℝ) / ((k : ℝ) + 1)) ∈ counterA := by
    intro k
    right
    exact ⟨k, rfl⟩
  have hφ0 : φ 0 = 0 := hφ_zero_on 0 hmem0
  have hφk : ∀ k : ℕ, φ (1 / ((k : ℝ) + 1)) = 0 := fun k => hφ_zero_on _ (hmemk k)
  have hd0 : deriv φ 0 = 0 := hφ_deriv_on 0 hmem0
  have hdk : ∀ k : ℕ, deriv φ (1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) :=
    fun k => hφ_deriv_on _ (hmemk k)
  have hφ_cont : Continuous φ := hφ_smooth.continuous
  have hd_diff : DifferentiableAt ℝ (deriv φ) 0 := by
    have h1 : Differentiable ℝ (iteratedDeriv 1 φ) :=
      hφ_smooth.differentiable_iteratedDeriv 1 (by simp)
    rw [iteratedDeriv_one] at h1
    exact h1 0
  have hslope : Filter.Tendsto (fun t : ℝ => t⁻¹ • (deriv φ (0 + t) - deriv φ 0))
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv φ) 0)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hd_diff.hasDerivAt
  have hlim_inv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim_inv_ne : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
      Filter.atTop (𝓝[≠] (0 : ℝ)) := by
    rw [nhdsWithin, Filter.tendsto_inf]
    refine ⟨hlim_inv, Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun k => ?_)⟩
    exact ne_of_gt (by positivity)
  have hdd_eq_one : deriv (deriv φ) 0 = 1 := by
    have h1 : Filter.Tendsto (fun k : ℕ => (1 : ℝ)) Filter.atTop (𝓝 (deriv (deriv φ) 0)) := by
      have hcomp := hslope.comp hlim_inv_ne
      refine hcomp.congr fun k => ?_
      simp only [Function.comp_apply, zero_add, hd0, sub_zero, hdk k, smul_eq_mul]
      field_simp
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hrolle : ∀ k : ℕ, ∃ c ∈ Set.Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((1 : ℝ) / ((k : ℝ) + 1)),
      deriv φ c = 0 := by
    intro k
    have hlt : (1 : ℝ) / ((k : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have heq : φ (1 / ((k : ℝ) + 2)) = φ (1 / ((k : ℝ) + 1)) := by
      have h2 : φ (1 / ((k : ℝ) + 2)) = 0 := by
        have := hφk (k + 1)
        push_cast at this
        simpa [add_assoc, one_add_one_eq_two] using this
      rw [h2, hφk k]
    exact exists_deriv_eq_zero hlt hφ_cont.continuousOn heq
  choose c hc_mem hc_deriv using hrolle
  have hlim_c : Filter.Tendsto c Filter.atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_inv
      (fun k => le_of_lt (lt_trans (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)) (hc_mem k).1))
      (fun k => le_of_lt (hc_mem k).2)
  have hlim_c_ne : Filter.Tendsto c Filter.atTop (𝓝[≠] (0 : ℝ)) := by
    rw [nhdsWithin, Filter.tendsto_inf]
    refine ⟨hlim_c, Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun k => ?_)⟩
    exact ne_of_gt (lt_trans (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 2)) (hc_mem k).1)
  have hdd_eq_zero : deriv (deriv φ) 0 = 0 := by
    have h0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (𝓝 (deriv (deriv φ) 0)) := by
      have hcomp := hslope.comp hlim_c_ne
      refine hcomp.congr fun k => ?_
      simp [Function.comp_apply, zero_add, hd0, hc_deriv k]
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  linarith
