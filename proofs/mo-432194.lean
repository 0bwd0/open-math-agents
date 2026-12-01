import OMAStatements.S_mo_432194
import Mathlib
open Filter Topology OMA.S_mo_432194
private noncomputable def prob (t : ℝ) := Real.exp (-t)/(1+Real.exp (-t))
private lemma comp (t : ℝ) : 1-prob t = 1/(1+Real.exp (-t)) := by
  unfold prob
  field_simp
  ring
private def cost (x : Bool) : ℝ := if x then 1 else 0
private lemma lapLim (g : Bool → ℝ) : Tendsto (fun t => lap (prob t) t g) atTop (𝓝 (max (g false-cost false) (g true-cost true))) := by
  let a := g false
  let b := g true-1
  let m := max a b
  change Tendsto _ _ (𝓝 (max (g false-0) (g true-1)))
  rw [sub_zero]
  change Tendsto _ _ (𝓝 m)
  have herr : Tendsto (fun t : ℝ => Real.log 2 / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun t : ℝ => m - Real.log 2/t) (h := fun t : ℝ => m + Real.log 2/t)
  · simpa using (tendsto_const_nhds (x := m)).sub herr
  · simpa using (tendsto_const_nhds (x := m)).add herr
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have ha : Real.exp (t*a) ≤ Real.exp (t*m) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left ..) ht.le)
    have hb : Real.exp (t*b) ≤ Real.exp (t*m) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right ..) ht.le)
    have hl : Real.exp (t*m) ≤ Real.exp (t*a) + Real.exp (t*b) := by
      rcases le_total a b with h|h
      · simp only [m,max_eq_right h]; linarith [Real.exp_pos (t*a)]
      · simp only [m,max_eq_left h]; linarith [Real.exp_pos (t*b)]
    have hu : Real.exp (t*a) + Real.exp (t*b) ≤ 2 * Real.exp (t*m) := by linarith
    have hd : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he : mean (prob t) (fun x => Real.exp (t*g x)) = (Real.exp (t*a)+Real.exp (t*b))/(1+Real.exp (-t)) := by
      unfold mean
      rw [comp]
      have hx : Real.exp (t*b) = Real.exp (-t)*Real.exp (t*g true) := by rw [← Real.exp_add]; congr 1; dsimp [b]; ring
      rw [hx]; unfold prob a; ring
    unfold lap
    rw [he, Real.log_div (by positivity) (by positivity)]
    have lo := Real.log_le_log (Real.exp_pos _) hl
    have hi := Real.log_le_log (by positivity) hu
    rw [Real.log_exp] at lo
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hi
    have ld : 0 ≤ Real.log (1+Real.exp (-t)) := Real.log_nonneg (by linarith [Real.exp_pos (-t)])
    have ud : Real.log (1+Real.exp (-t)) ≤ Real.log 2 := Real.log_le_log (by positivity) (by linarith)
    field_simp [ht.ne']
    linarith
private lemma expandKL (t r : ℝ) (hr : r ∈ Set.Ioo 0 1) : kl r (prob t) = (1-r)*Real.log (1-r) + r*Real.log r + Real.log (1+Real.exp (-t)) + r*t := by
  have h := hr.1
  have h' : 0 < 1-r := sub_pos.mpr hr.2
  unfold kl
  rw [comp]
  unfold prob
  simp only [Real.log_div (by positivity : 1-r ≠ 0) (by positivity : 1/(1+Real.exp (-t)) ≠ 0), Real.log_div h.ne' (by positivity : Real.exp (-t)/(1+Real.exp (-t)) ≠ 0), Real.log_div (by norm_num : (1:ℝ) ≠ 0) (by positivity : 1+Real.exp (-t) ≠ 0), Real.log_div (Real.exp_pos _).ne' (by positivity : 1+Real.exp (-t) ≠ 0), Real.log_one, Real.log_exp]
  ring
private lemma ent (z : ℝ) (hz : 0 < z) : z*Real.log (1/2) + z - 1/2 ≤ z*Real.log z := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1/2 : ℝ)/z)
  rw [Real.log_div (by norm_num) hz.ne'] at h
  have hh := mul_le_mul_of_nonneg_right h hz.le
  field_simp [hz.ne'] at hh
  nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432194.main) := by
  intro hall
  have hhalf : (1/2:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  have h := hall prob (fun _ => 1/2) cost cost false (by
    intro t ht
    refine ⟨⟨by unfold prob; positivity, ?_⟩, hhalf⟩
    unfold prob
    apply (div_lt_one (by positivity)).mpr
    linarith) lapLim (by
      intro t ht r hr
      rw [expandKL _ _ hr, expandKL _ _ hhalf]
      simp only [mean,cost,Bool.false_eq_true,if_false,if_true,mul_zero,zero_add,mul_one]
      have h1 := ent r hr.1
      have h2 := ent (1-r) (sub_pos.mpr hr.2)
      norm_num only [show (1-(1/2):ℝ) = 1/2 by norm_num]
      field_simp [ht.ne']
      nlinarith) (by simp)
  have hlim : Tendsto (fun _ : ℝ => (1/2:ℝ)) atTop (𝓝 (0:ℝ)) := by simpa [mean,cost] using h.1
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds (x := (1/2:ℝ)))
  norm_num at heq
