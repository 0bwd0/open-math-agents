import OMAStatements.S_mo_248252
import Mathlib

open OMA.S_mo_248252 Polynomial
open scoped BigOperators

private noncomputable def E (n : ℕ) : ℝ := 1/2 + (n : ℝ)
private theorem emono : StrictMono E := by
  intro i j h
  unfold E
  linarith [show (i : ℝ) < j by exact_mod_cast h]
private theorem epow (n : ℕ) {x : ℝ} (hx : 0 < x) : x ^ E n = x ^ (1/2 : ℝ) * x ^ n := by
  rw [E, Real.rpow_add hx, Real.rpow_natCast]
private noncomputable def F (x : ℝ) : ℝ := (x ^ (1/2 : ℝ) * x) * (1-x)⁻¹
private theorem fsum {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => x ^ E (n+1)) (F x) := by
  apply ((hasSum_geometric_of_lt_one hx.1.le hx.2).mul_left (x ^ (1/2 : ℝ) * x)).congr_fun
  intro n
  rw [epow _ hx.1, pow_succ]
  ring
private def w (n : ℕ) : ℝ := if n = 0 then 0 else 1

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  classical
  refine ⟨F, fun _ => 1, fun n => E (n+1), ⟨fun i j h => emono (by omega), by simp, ?_⟩, ?_⟩
  · intro x hx
    simpa using fsum hx
  intro S hS ε hε
  let P : ℝ[X] := ∏ s ∈ S, (X - C s)
  let R := Finset.range (P.natDegree+1)
  let B := ∑ i ∈ R, |P.coeff i|
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let t := min (ε/2) (1/(B+1))
  have ht : 0 < t := lt_min (by linarith) (by positivity)
  have hte : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htB : t * (B+1) ≤ 1 := (le_div_iff₀ (by linarith : 0 < B+1)).mp (min_le_right _ _)
  have hc (i : ℕ) : |P.coeff i| ≤ B := by
    by_cases hi : i ∈ R
    · exact Finset.single_le_sum (fun j _ => abs_nonneg (P.coeff j)) hi
    · have hd : P.natDegree < i := Nat.lt_of_succ_le (by simpa [R] using hi)
      simpa [coeff_eq_zero_of_natDegree_lt hd] using hB
  have hsmall (i : ℕ) : |t * P.coeff i| < 1 := by
    rw [abs_mul, abs_of_pos ht]
    have := mul_le_mul_of_nonneg_left (hc i) ht.le
    linarith
  have h0 : P.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    apply Finset.prod_ne_zero_iff.mpr
    intro s hs
    simpa using (hS s hs).1.ne'
  let g := fun x : ℝ => F x + t * x ^ (1/2 : ℝ) * P.eval x
  refine ⟨g, fun n => w n + t * P.coeff n, E, ⟨emono, ?_, ?_⟩, by norm_num [E], ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · simpa [hn, w] using mul_ne_zero ht.ne' h0
    · simp only [w, if_neg hn]
      have := (abs_lt.mp (hsmall n)).1
      linarith
  · intro x hx
    have hbase : HasSum (fun n => w n * x ^ E n) (F x) := by
      apply (hasSum_nat_add_iff' 1).mp
      simpa [w] using fsum hx
    have hpoly : HasSum (fun n => P.coeff n * x ^ n) (P.eval x) := by
      rw [eval_eq_sum_range]
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      have hd : P.natDegree < n := Nat.lt_of_succ_le (by simpa using hn)
      simp [coeff_eq_zero_of_natDegree_lt hd]
    apply (hbase.add (hpoly.mul_left (t * x ^ (1/2 : ℝ)))).congr_fun
    intro n
    simp only [epow _ hx.1]
    ring
  · intro x hx
    have he : P.eval x = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero hx (sub_self x)
    simp [g, he]
  · intro x hx
    have he : |P.eval x| ≤ 1 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C, Finset.abs_prod]
      apply Finset.prod_le_one
      · intros; positivity
      · intro s hs
        have := hS s hs
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, this.1, this.2]
    have hp : |x ^ (1/2 : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
      exact Real.rpow_le_one hx.1.le hx.2.le (by norm_num)
    simp only [g, add_sub_cancel_left, abs_mul, abs_of_pos ht]
    calc
      _ ≤ t * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hp ht.le) he (abs_nonneg _) (by positivity)
      _ < ε := by simpa using hte
