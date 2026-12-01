import OMAStatements.S_mo_414524
import Mathlib
open OMA.S_mo_414524 Filter Topology Finset
private def axis (k : ℕ) : Fin 2 → ℤ := ![(k : ℤ)+1, 0]
private lemma axis_inj : Function.Injective axis := by
  intro a b h
  have he := congrFun h 0
  simp [axis] at he
  exact he
private lemma rad (k : ℕ) : radius (axis k) = (k : ℝ)+1 := by
  simp [radius, Fin.sum_univ_two, axis, Real.sqrt_sq, show 0 ≤ (k : ℝ)+1 by positivity]
private lemma lower (N : ℕ) : (∑ k ∈ range N, ((k : ℝ)+1)⁻¹) ≤ (sphSum (0 : Fin 2 → ℝ) 1 N).re := by
  classical
  have hs : (range N).image axis ⊆ ball 2 (N : ℝ) := by
    intro m hm
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hm
    have h := mem_range.mp hk
    simp only [ball, mem_filter, mem_Icc, Int.floor_natCast, rad]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i; fin_cases i <;> simp [axis] <;> omega
    · intro i; fin_cases i <;> simp [axis] <;> omega
    · intro he; have hz := congrFun he 0; simp [axis] at hz <;> omega
    · exact_mod_cast h
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun m => (radius m)⁻¹) hs (by intro i _ _; unfold radius; positivity)
  rw [sum_image (fun a _ b _ he => axis_inj he)] at hl
  simpa [sphSum, Complex.re_sum, rad, ← Complex.ofReal_inv] using hl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro H
  obtain ⟨z,hz⟩ := (H 2 (by decide) 0 1 (by norm_num)).1 (by norm_num)
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (hz.comp tendsto_natCast_atTop_atTop)
  have hn : ¬ Summable (fun k : ℕ => ((k : ℝ)+1)⁻¹) := by
    intro hs
    have hp : Summable (fun k : ℕ => ((k+1 : ℕ) : ℝ)^(-1 : ℝ)) := by
      convert hs using 1
      funext j
      rw [Real.rpow_neg_one]
      norm_num
    have hh := Real.summable_nat_rpow.mp ((summable_nat_add_iff 1).mp hp)
    linarith
  have hd := (not_summable_iff_tendsto_nat_atTop_of_nonneg (f := fun k : ℕ => ((k : ℝ)+1)⁻¹) (by intro i; positivity)).mp hn
  have he := (tendsto_atTop.1 hd (z.re+1)).and (ht.eventually (gt_mem_nhds (show z.re < z.re+1 by linarith)))
  obtain ⟨k,hk,hl⟩ := he.exists
  have := lower k
  change (sphSum (0 : Fin 2 → ℝ) 1 k).re < z.re + 1 at hl
  linarith
