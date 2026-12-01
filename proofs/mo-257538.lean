import OMAStatements.S_mo_257538
import Mathlib
open OMA.S_mo_257538 Set
open scoped ContDiff
private noncomputable def y (t : ℝ) := t * Real.smoothTransition (4*t-2)
private noncomputable def g (t : ℝ) : Fin 2 → ℝ := ![1-t, y t]
private def deg (k : ℕ) : Fin 2 → ℕ := ![1,k+1]
private noncomputable def v (t : ℝ) := (1-t)*y t/2/(1-y t)
private lemma late {t : ℝ} (ht : 3/4 ≤ t) : y t = t := by
  simp [y, Real.smoothTransition.one_of_one_le (show 1 ≤ 4*t-2 by linarith)]
private lemma early {t : ℝ} (ht : t ≤ 1/2) : y t = 0 := by
  simp [y, Real.smoothTransition.zero_of_nonpos (show 4*t-2 ≤ 0 by linarith)]
private lemma bounds {t : ℝ} (ht : 0 ≤ t) : 0 ≤ y t ∧ y t ≤ t := by
  constructor
  · exact mul_nonneg ht (Real.smoothTransition.nonneg _)
  · exact mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)
private lemma vlate {t : ℝ} (ht : 3/4 ≤ t) (h : t < 1) : v t = t/2 := by
  rw [v, late ht]; field_simp [ne_of_gt (sub_pos.mpr h)] <;> ring
private lemma terms (t : ℝ) : term (fun _ => 1/2) deg (g t) = fun k => ((1-t)*y t/2)*(y t)^k := by
  funext k; simp [term,deg,g,Fin.prod_univ_two,pow_succ]; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_257538.main) := by
  intro H
  specialize H 2 1 (by decide) (by decide) (fun _ => 1/2) deg (by intro; norm_num) (by
    intro k l h
    have h' := congrFun h (1 : Fin 2)
    simpa [deg] using h') g v
  have hs : ContDiff ℝ ∞ y := by
    unfold y
    apply ContDiff.mul contDiff_id
    apply Real.smoothTransition.contDiff.comp
    fun_prop
  have hg : ContDiffOn ℝ ∞ g (Icc 0 1) := by
    apply ContDiff.contDiffOn
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · change ContDiff ℝ ∞ (fun t : ℝ => 1-t); fun_prop
    · exact hs
  have h1 : v 1 = 0 := by simp [v]
  specialize H hg (by intro i; fin_cases i <;> norm_num [g, early (t := 0) (by norm_num), late (t := 1) (by norm_num)]) (by
    intro t ht i
    obtain ⟨ha,hb⟩ := ht
    obtain ⟨hc,hd⟩ := bounds ha.le
    fin_cases i
    · change 0 ≤ 1-t ∧ 1-t < 1; constructor <;> linarith
    · exact ⟨hc, hd.trans_lt hb⟩) (by
    intro t ht
    rw [terms]
    obtain ⟨ha,hb⟩ := ht
    rcases eq_or_lt_of_le hb with rfl|hb
    · simp [v,hasSum_zero]
    obtain ⟨hc,hd⟩ := bounds ha
    have he : y t < 1 := hd.trans_lt hb
    constructor
    · rw [v, div_eq_mul_inv ((1-t)*y t/2) (1-y t)]
      exact (hasSum_geometric_of_norm_lt_one (ξ := y t) (by rwa [Real.norm_eq_abs, abs_of_nonneg hc])).mul_left _
    · rw [v, div_lt_iff₀ (by linarith : 0 < 1-y t)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr he.le)]) (by
    refine ⟨1/2, by norm_num [mem_Ioo], ?_⟩
    intro t ht; simp [v, early ht.2]) h1 (by
    refine ⟨3/4,7/8,by norm_num,by norm_num,by norm_num,?_⟩
    intro t ht; obtain ⟨ha,hb⟩ := ht
    rw [vlate ha (by linarith)]; linarith)
  obtain ⟨δ,hδ,h⟩ := Metric.continuousWithinAt_iff.mp (H 1 (by norm_num [mem_Icc])) (1/4) (by norm_num)
  let e := min (δ/2) (1/4)
  have hp : 0 < e := lt_min (by linarith) (by norm_num)
  have he : e ≤ 1/4 := min_le_right _ _
  have hd : e ≤ δ/2 := min_le_left _ _
  have hh := h (x := 1-e) (by constructor <;> linarith) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, h1, sub_zero, vlate (by linarith) (by linarith), abs_lt] at hh
  linarith [hh.2]
