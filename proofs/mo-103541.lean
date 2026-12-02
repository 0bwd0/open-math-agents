import OMAStatements.S_mo_103541
import Mathlib
open OMA.S_mo_103541 MeasureTheory Set
private lemma enpos (v : ℕ → ℝ → ℝ) (j : ℕ) (t : ℝ) : 0 ≤ energy v j t := Finset.sum_nonneg fun _ _ => sq_nonneg _
private lemma acsum {a b : ℝ} {v : ℕ → ℝ → ℝ} (S : Finset ℕ) (h : ∀ n, AbsolutelyContinuousOnInterval (v n) a b) : AbsolutelyContinuousOnInterval (fun x => ∑ n ∈ S, v n x) a b := by
 classical
 induction S using Finset.induction_on with
 | empty => simp only [Finset.sum_empty]; apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop
 | insert n S hn ih => simpa [Finset.sum_insert, hn, Pi.add_def] using (h n).add ih
private lemma compareE {T t l b : ℝ} {E : ℝ → ℝ} (ht : t ∈ Icc 0 T) (hl : 0 < l) (hb : 0 ≤ b) (hE : 0 ≤ E 0) (ac : AbsolutelyContinuousOnInterval E 0 T) (hd : ∀ᵐ x ∂volume, x ∈ Icc 0 T → ∃ d, HasDerivAt E d x ∧ d + l * E x ≤ l*b) : E t ≤ E 0 + b := by
 let g := fun x : ℝ => Real.exp (l*x) * (E x - b)
 have hsub : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1,uIcc_of_le (ht.1.trans ht.2)]; exact Icc_subset_Icc_right ht.2
 have hg : AbsolutelyContinuousOnInterval g 0 t := by
  apply AbsolutelyContinuousOnInterval.mul
  · apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  · exact (ac.mono hsub).sub (by apply ContDiffOn.absolutelyContinuousOnInterval; fun_prop)
 have hle : (∫ x in (0:ℝ)..t, deriv g x) ≤ ∫ _x in (0:ℝ)..t, (0:ℝ) := by
  apply intervalIntegral.integral_mono_ae_restrict ht.1 hg.intervalIntegrable_deriv intervalIntegrable_const
  apply (ae_restrict_iff' measurableSet_Icc).mpr
  filter_upwards [hd] with x hx hxt
  obtain ⟨d,hdx,hineq⟩ := hx ⟨hxt.1,hxt.2.trans ht.2⟩
  have he := (((hasDerivAt_id x).const_mul l).exp).mul (hdx.sub_const b)
  rw [show deriv g x = _ from he.deriv]
  dsimp
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (l*x)).le (show d + l*(E x-b) ≤ 0 by linarith)]
 rw [hg.integral_deriv_eq_sub] at hle
 simp [g] at hle
 by_contra! hc
 have he : 1 ≤ Real.exp (l*t) := Real.one_le_exp (mul_nonneg hl.le ht.1)
 nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ E t-b by linarith)]
theorem OMA.solution : type_of% @OMA.S_mo_103541.main := by
 intro T w u f hT hw ac pde hi hf
 obtain ⟨A,hA⟩ := hi
 obtain ⟨B,hB⟩ := hf
 have hw0 : 0 < w := by linarith
 have bound (j : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : energy u j t ≤ energy u j 0 + max B 0 / (w^j * (4^j)^2) := by
  apply compareE (l := 4^j) ht (by positivity) (by positivity) (enpos ..)
  · apply acsum
    intro n
    simpa [Pi.mul_def,pow_two] using (ac n).mul (ac n)
  · filter_upwards [pde,hB] with x hx hbx hxt
    have hfj : w^j * energy f j x ≤ max B 0 := calc
     _ ≤ sob w f (j+1) x := by
      rw [sob, Finset.sum_range_succ]; linarith [Finset.sum_nonneg (s := Finset.range j) (fun i _ => mul_nonneg (pow_nonneg hw0.le i) (enpos f i x))]
     _ ≤ _ := (hbx hxt _).trans (le_max_left ..)
    let D := fun n : ℕ => 2 * u n x * (-(n:ℝ)^2*u n x + f n x)
    have hh (n : ℕ) : HasDerivAt (fun y => u n y ^ 2) (D n) x := by simpa [D,Pi.pow_def] using ((hx hxt n).pow 2)
    refine ⟨∑ n ∈ band j, D n, HasDerivAt.fun_sum (fun n _ => hh n), ?_⟩
    have hl : 0 < (4:ℝ)^j := by positivity
    have hsum : ∑ n ∈ band j, ((4:ℝ)^j * (D n + 4^j*u n x^2)) ≤ energy f j x := by
     apply Finset.sum_le_sum
     intro n hn
     have hn' : (2:ℝ)^j ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
     have hn2 : (4:ℝ)^j ≤ (n:ℝ)^2 := by rw [show (4:ℝ)=2^2 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hn' _
     dsimp [D]
     nlinarith [sq_nonneg ((4:ℝ)^j*u n x-f n x), mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hn2)) (sq_nonneg (u n x))]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    change _ + _ * (∑ n ∈ band j, u n x^2) ≤ _
    have hwj : 0 < w^j := pow_pos hw0 _
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hwj.le) hl.le, mul_le_mul_of_nonneg_left hfj hl.le]
 have hcont : ContinuousOn (u 0) (Icc 0 T) := by simpa only [uIcc_of_le hT.le] using (ac 0).continuousOn
 obtain ⟨z,hz,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le) (hcont.pow 2)
 refine ⟨u 0 z^2 + A + max B 0 / (1-w⁻¹), ?_⟩
 intro t ht J
 have hh : sob 16 u J t ≤ sob 16 u J 0 + (∑ j ∈ Finset.range J, (w⁻¹)^j)*max B 0 := by
  rw [sob,sob,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (bound j t ht) (show 0 ≤ (16:ℝ)^j by positivity)
  convert h using 1
  rw [mul_add, inv_pow, show (16:ℝ)^j = ((4:ℝ)^j)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num]
  field_simp
 have hw' : w⁻¹ < 1 := inv_lt_one_of_one_lt₀ hw
 have hgeom : (∑ j ∈ Finset.range J, (w⁻¹)^j) ≤ 1/(1-w⁻¹) := by
  apply (le_div_iff₀ (by linarith)).mpr
  nlinarith [geom_sum_mul w⁻¹ J, show 0 ≤ (w⁻¹)^J by positivity]
 have hm := hmax ht
 change u 0 t^2 ≤ u 0 z^2 at hm
 rw [div_eq_mul_inv] at *
 nlinarith [hA J, mul_le_mul_of_nonneg_right hgeom (le_max_right B 0)]
