import OMAStatements.S_mo_405958
import Mathlib
open OMA.S_mo_405958 MeasureTheory ProbabilityTheory Finset
private lemma integ {m : ℕ} (β : ℝ) (s : Finset (Fin m)) : Integrable (fun x => energy β x s) (Measure.pi (fun _ : Fin m => gaussianReal 0 1)) := by
  apply (integrable_finsetSum s (f := fun j (x : Fin m → ℝ) => |x j|) (fun j _ => ((measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) j).integrable_comp_of_integrable IsGaussian.integrable_id).abs)).mono'
  · unfold energy
    apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with x
    unfold energy
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show 0 ≤ ∑ j ∈ s, Real.exp (β*x j) by positivity)]
    by_cases hs : s.Nonempty
    · apply (div_le_iff₀ (sum_pos (fun j _ => Real.exp_pos _) hs)).2
      calc
        _ ≤ ∑ j ∈ s, |x j * Real.exp (β*x j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := by
          rw [sum_mul]
          apply sum_le_sum
          intro i hi
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => (Real.exp_pos (β*x j)).le) hi) (abs_nonneg _)
    · simp [not_nonempty_iff_eq_empty.mp hs]
private lemma step {k : ℕ} (hk : 2 ≤ k) (β : ℝ) (hb : 0 ≤ β) (x : Fin (k+1) → ℝ) : (∑ i, energy β x (univ.erase i)) / (k+1 : ℝ) ≤ energy β x univ := by
  let w := fun i => Real.exp (β*x i)
  let S := ∑ i, w i
  let A := ∑ i, x i*w i
  have hw (i) : 0 < w i := Real.exp_pos _
  have hS : 0 < S := sum_pos (fun i _ => hw i) univ_nonempty
  have hD (i) : 0 < S - w i := by
    rw [show S - w i = ∑ j ∈ univ.erase i, w j by have := sum_erase_add univ w (mem_univ i); dsimp [S]; linarith]
    apply sum_pos (fun j _ => hw j)
    apply Finset.card_pos.mp
    simp [Finset.card_erase_of_mem]
    omega
  let d := fun i j => w i*w j*(x i-x j)/(S*(S-w i))
  have hd i : energy β x univ - energy β x (univ.erase i) = ∑ j, d i j := by
    change A/S - (∑ j ∈ univ.erase i, x j*w j)/(∑ j ∈ univ.erase i, w j) = _
    rw [show (∑ j ∈ univ.erase i, x j*w j) = A-x i*w i by have := sum_erase_add univ (fun j => x j*w j) (mem_univ i); dsimp [A]; linarith, show (∑ j ∈ univ.erase i, w j) = S-w i by have := sum_erase_add univ w (mem_univ i); dsimp [S]; linarith]
    have he (j) : w i*w j*(x i-x j) = (w i*x i)*w j - w i*(x j*w j) := by ring
    simp only [d, ← sum_div, he, sum_sub_distrib, ← mul_sum]
    change A/S - (A-x i*w i)/(S-w i) = ((w i*x i)*S-w i*A)/(S*(S-w i))
    field_simp [hS.ne', (hD i).ne'] <;> ring
  have hp i j : 0 ≤ d i j + d j i := by
    have h : 0 ≤ (x i-x j)*(w i-w j) := by
      rcases le_total (x i) (x j) with h|h
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hb)))
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hb)))
    have he : d i j + d j i = w i*w j*((x i-x j)*(w i-w j))/(S*(S-w i)*(S-w j)) := by
      dsimp only [d]
      field_simp [hS.ne', (hD i).ne', (hD j).ne'] <;> ring
    rw [he]
    exact div_nonneg (mul_nonneg (mul_nonneg (hw i).le (hw j).le) h) (mul_nonneg (mul_nonneg hS.le (hD i).le) (hD j).le)
  have hh := sum_nonneg (s := univ) (fun i _ => sum_nonneg (s := univ) (fun j _ => hp i j))
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun i j => d j i)] at hh
  have ht : 0 ≤ ∑ i, (energy β x univ - energy β x (univ.erase i)) := by simp only [hd]; linarith
  rw [sum_sub_distrib] at ht
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at ht
  apply (div_le_iff₀ (by positivity)).2
  linarith [mul_comm (energy β x univ) (k+1 : ℝ)]
theorem OMA.solution : type_of% @OMA.S_mo_405958.main := by
  intro β n k hb hn hk
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply integral_mono _ (integ β univ) (step hk β hb)
  exact (integrable_finsetSum univ (fun i _ => integ β (univ.erase i))).div_const _
