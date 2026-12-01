import OMAStatements.S_mo_459869
import Mathlib
open Set MeasureTheory OMA.S_mo_459869
private def v : Fin 2 → ℝ := ![0,1]
private lemma vr : range v = {0,1} := by
  ext x
  simp [v, or_comm]
private def box (a b c d : ℝ) : Set (Fin 2 → ℝ) := univ.pi ![Icc a b, Icc c d]
private lemma boxmem {a b c d : ℝ} {w : Fin 2 → ℝ} : w ∈ box a b c d ↔ w 0 ∈ Icc a b ∧ w 1 ∈ Icc c d := by
  simp [box, Set.mem_pi, Fin.forall_fin_two]
private lemma boxvol (a b c d : ℝ) : Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) (box a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  simp [box, Measure.pi_pi, Fin.prod_univ_two, Real.volume_Icc]
private lemma sample_eq : sample v = fun w => w 1 / (w 0 + w 1) := by
  funext w
  simp [sample, v, Fin.sum_univ_two, smul_eq_mul, div_eq_inv_mul]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459869.main) := by
  intro H
  have hi : Function.Injective v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [v] at *
  have h := H ℝ 2 (by decide) v hi
  dsimp only at h
  rw [vr, convexHull_pair, segment_eq_Icc (by norm_num)] at h
  specialize h (by rw [interior_Icc]; exact ⟨1/2, by constructor <;> norm_num⟩) (Set.extremePoints_Icc (by norm_num))
  rw [sample_eq] at h
  have hv : volume (Icc (0:ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  rw [hv, inv_one, one_smul] at h
  let T := Icc (0:ℝ) (1/8)
  have eq := congrArg (fun μ : Measure ℝ => μ T) h
  have mt : MeasurableSet T := measurableSet_Icc
  have mf : Measurable (fun w : Fin 2 → ℝ => w 1 / (w 0 + w 1)) := by fun_prop
  simp only [Measure.map_apply mf mt, weights, Measure.restrict_apply (mt.preimage mf), Measure.restrict_apply mt] at eq
  have ht : T ∩ Icc (0:ℝ) 1 = T := inter_eq_left.mpr (Icc_subset_Icc le_rfl (by norm_num))
  rw [ht, show T = Icc (0:ℝ) (1/8) from rfl, Real.volume_Icc] at eq
  have sub : ((fun w : Fin 2 → ℝ => w 1 / (w 0 + w 1)) ⁻¹' T ∩ univ.pi (fun _ => Icc 0 1)) ⊆ box 0 (1/2) 0 (1/14) ∪ box (1/2) 1 0 (1/7) := by
    rintro w ⟨htw, hw⟩
    have hx := hw 0 (mem_univ _)
    have hy := hw 1 (mem_univ _)
    change w 0 ∈ Icc (0:ℝ) 1 at hx
    change w 1 ∈ Icc (0:ℝ) 1 at hy
    change w 1 / (w 0 + w 1) ∈ Icc (0:ℝ) (1/8) at htw
    obtain ⟨hx0,hx1⟩ := hx
    obtain ⟨hy0,hy1⟩ := hy
    have hh : 7 * w 1 ≤ w 0 := by
      by_cases hz : 0 < w 0 + w 1
      · have hd := (div_le_iff₀ hz).mp htw.2
        linarith
      · linarith
    by_cases hc : w 0 ≤ 1/2
    · exact Or.inl (boxmem.mpr ⟨⟨hx0,hc⟩,hy0,by linarith⟩)
    · exact Or.inr (boxmem.mpr ⟨⟨by linarith,hx1⟩,hy0,by linarith⟩)
  have bound := (measure_mono (μ := Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ))) sub).trans (measure_union_le _ _)
  rw [eq, boxvol, boxvol, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)] at bound
  norm_num at bound
