import OMAStatements.S_mo_192093
import Mathlib
open OMA.S_mo_192093 Filter Topology
private theorem transProd {d} (T : ℕ → Mat d) (h : ∀ n, Transition (T n)) (n) : Transition (prodM T n) := by
  induction n with
  | zero => constructor <;> simp [prodM, Matrix.one_apply] <;> intros <;> positivity
  | succ n ih =>
    constructor
    · intro i j
      change 0 ≤ ∑ k, prodM T n i k * T n k j
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih.1 i k) ((h n).1 k j)
    · intro i
      simp only [prodM, Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (h n).2, mul_one]
      exact ih.2 i
private theorem small {a b : ℕ → ℝ} (ha : ∀ n, |a n| ≤ 1) (hb : Tendsto b atTop (𝓝 0)) : Tendsto (fun n => a n * b n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp hb)
  intro n
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  simpa using mul_le_mul_of_nonneg_right (ha n) (abs_nonneg (b n))
private theorem sumZero {d : ℕ} {f : Fin d → ℕ → ℝ} (h : ∀ k, Tendsto (f k) atTop (𝓝 0)) : Tendsto (fun n => ∑ k, f k n) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum Finset.univ (fun k _ => h k)
theorem OMA.solution : type_of% @OMA.S_mo_192093.main := by
  intro d hd T M P B hT hM hc hp hB i j
  let A := prodM T
  have ab (n k l) : |A n k l| ≤ 1 := by
    have h := transProd T hT n
    rw [abs_of_nonneg (h.1 k l), ← h.2 k]
    exact Finset.single_le_sum (fun x _ => h.1 k x) (Finset.mem_univ l)
  have ap (n) : A n * P = P := by
    induction n with
    | zero => simp [A, prodM]
    | succ n ih => change (A n * T n) * P = P; rw [mul_assoc, hp, ih]
  let E := fun n => A n * (T n - M) * B
  have he (k l) : Tendsto (fun n => (A n * (T n - M)) k l) atTop (𝓝 0) := by
    simp only [Matrix.mul_apply, Matrix.sub_apply]
    apply sumZero
    intro r
    apply small (fun n => ab n k r)
    simpa using (hc r l).sub (tendsto_const_nhds (x := M r l))
  have he' : Tendsto (fun n => E n i j) atTop (𝓝 0) := by
    change Tendsto (fun n => ∑ r, (A n * (T n - M)) i r * B r j) _ _
    apply sumZero
    intro r
    simpa using (he i r).mul_const (B r j)
  let C := B - 1
  have ident (n) : A (n+1) = P + E n + (A n - A (n+1)) * C := by
    have h := congrArg (fun X : Mat d => A n * X) hB
    simp only [← mul_assoc, mul_sub, sub_mul, mul_one, ap] at h
    have hp' : P = A n - (A n * B - A n * M * B) := by rw [h]; abel
    change A n * T n = P + A n * (T n - M) * B + (A n - A n * T n) * (B - 1)
    rw [hp']; simp only [mul_sub, sub_mul, mul_one]; abel
  have tel (N) : ∑ n ∈ Finset.range N, (A n - A (n+1)) * C = (A 0 - A N) * C := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, ← add_mul]; congr 1; abel
  have bound (n k) : |(A 0 i k - A n i k)/2| ≤ 1 := by
    rw [abs_div]; norm_num; have h := abs_sub (A 0 i k) (A n i k); linarith [ab 0 i k, ab n i k]
  have vanish : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ((A 0 - A N) * C) i j) atTop (𝓝 0) := by
    simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.mul_sum]
    apply sumZero
    intro k
    have hh := small (fun n => bound n k) (tendsto_const_div_atTop_nhds_zero_nat (2 * C k j))
    convert hh using 1 <;> ext n <;> simp [div_eq_mul_inv] <;> ring
  have hh := ((tendsto_const_nhds (x := P i j)).add he'.cesaro).add vanish
  simp only [add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  change P i j + (N : ℝ)⁻¹ * _ + (N : ℝ)⁻¹ * _ = (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, A (n+1) i j
  have hs : ∑ n ∈ Finset.range N, A (n+1) i j = ∑ n ∈ Finset.range N, (P i j + E n i j + ((A n - A (n+1))*C) i j) := Finset.sum_congr rfl (fun n _ => congrArg (fun X : Mat d => X i j) (ident n))
  have ht := congrArg (fun X : Mat d => X i j) (tel N)
  simp only [Matrix.sum_apply] at ht
  rw [hs, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ht]
  have hn : (N : ℝ) ≠ 0 := by positivity
  field_simp [hn] <;> ring
