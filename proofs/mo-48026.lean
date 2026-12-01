import OMAStatements.S_mo_48026
import Mathlib
open OMA.S_mo_48026 Set
private noncomputable def F {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (x : ℝ) :=
  -(∑ i, a i) * x + ∑ j, Real.log (1 - Real.exp (-(b j * x)))
private lemma den {u x : ℝ} (hu : 0 < u) (hx : 0 < x) : 0 < Real.exp (u*x) - 1 := by
  have := Real.exp_lt_exp.mpr (mul_pos hu hx); simpa using this
private lemma fac {u x : ℝ} (hu : 0 < u) (hx : 0 < x) : 0 < 1 - Real.exp (-(u*x)) := by
  have := Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hu hx)); simpa using this
private lemma lin (u x : ℝ) : HasDerivAt (fun y : ℝ => u*y) u x := by
  have h : HasDerivAt (fun y : ℝ => u*y) (u*1) x := HasDerivAt.const_mul u (hasDerivAt_id x)
  simpa only [mul_one] using h
private lemma FD {m k} {a : Fin m → ℝ} {b : Fin k → ℝ} (hb : ∀ j, 0 < b j) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (F a b) (-(∑ i, a i) + tailScore b x) x := by
  apply HasDerivAt.add
  · exact lin _ _
  · apply HasDerivAt.fun_sum
    intro j _
    have hlin : HasDerivAt (fun y : ℝ => -(b j*y)) (-(b j)) x := (lin _ _).neg
    have hl := (hlin.exp).const_sub 1 |>.log (fac (hb j) hx).ne'
    rw [show b j/(Real.exp (b j*x)-1) = -(Real.exp (-(b j*x)) * -(b j)) / (1 - Real.exp (-(b j*x))) by
      apply (div_eq_div_iff (den (hb j) hx).ne' (fac (hb j) hx).ne').2
      rw [Real.exp_neg]; field_simp]
    exact hl
private lemma link {m k} (a : Fin m → ℝ) (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) {s : ℝ} (hs : 0 < s) :
    Real.exp (F a b (1/s)) = L a b s := by
  unfold F L
  rw [Real.exp_add, Real.exp_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp [div_eq_mul_inv, Real.exp_log (fac (hb _) (inv_pos.mpr hs))]
private lemma inc {m k} {a : Fin m → ℝ} {b : Fin k → ℝ} (hb : ∀ j, 0 < b j) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (h : ∀ y ∈ Ioo u v, (∑ i, a i) < tailScore b y) : F a b u < F a b v := by
  apply strictMonoOn_of_deriv_pos (convex_Icc u v) _ _ (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
  · intro y hy; exact (FD hb (hu.trans_le hy.1)).continuousAt.continuousWithinAt
  · rw [interior_Icc]; intro y hy; rw [(FD hb (hu.trans hy.1)).deriv]; linarith [h y hy]
private lemma dec {m k} {a : Fin m → ℝ} {b : Fin k → ℝ} (hb : ∀ j, 0 < b j) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (h : ∀ y ∈ Ioo u v, tailScore b y < ∑ i, a i) : F a b v < F a b u := by
  apply strictAntiOn_of_deriv_neg (convex_Icc u v) _ _ (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le) huv
  · intro y hy; exact (FD hb (hu.trans_le hy.1)).continuousAt.continuousWithinAt
  · rw [interior_Icc]; intro y hy; rw [(FD hb (hu.trans hy.1)).deriv]; linarith [h y hy]
theorem OMA.solution : type_of% @OMA.S_mo_48026.main := by
  intro m k a b hn ha hb
  have anti (hk : 0 < k) : StrictAntiOn (tailScore b) (Ioi 0) := by
    let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    intro u hu v hv huv
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro j _
    apply div_lt_div_of_pos_left (hb j) (den (hb j) hu)
    exact sub_lt_sub_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left huv (hb j))) _
  constructor
  · intro hm hk
    let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
    let A := ∑ i, a i
    have hA : 0 < A := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
    let j : Fin k := ⟨0,hk⟩
    let u := Real.log (1+b j/A) / b j
    let v := (k:ℝ)/A
    have harg : 1 < 1+b j/A := lt_add_of_pos_right _ (div_pos (hb j) hA)
    have hu : 0 < u := div_pos (Real.log_pos harg) (hb j)
    have hv : 0 < v := div_pos (by exact_mod_cast hk) hA
    have hlow : A ≤ tailScore b u := by
      have he : b j * u = Real.log (1+b j/A) := by dsimp [u]; field_simp [(hb j).ne']
      calc A = b j / (Real.exp (b j*u)-1) := by rw [he,Real.exp_log (by linarith)]; field_simp [(hb j).ne'] <;> ring
           _ ≤ _ := Finset.single_le_sum (f := fun i => b i / (Real.exp (b i*u)-1)) (fun i _ => (div_pos (hb i) (den (hb i) hu)).le) (Finset.mem_univ j)
    have hhigh : tailScore b v ≤ A := by
      calc tailScore b v ≤ ∑ _i : Fin k, 1/v := by
             apply Finset.sum_le_sum; intro i _; apply (div_le_div_iff₀ (den (hb i) hv) hv).2; linarith [Real.add_one_le_exp (b i*v)]
           _ = A := by simp [v]; field_simp
    have huv : u ≤ v := by by_contra! hh; exact (not_lt_of_ge (hhigh.trans hlow)) (anti hk hv hu hh)
    have hc : ContinuousOn (tailScore b) (Icc u v) := by
      unfold tailScore; apply continuousOn_finsetSum; intro i _
      apply ContinuousOn.div (by fun_prop) (by fun_prop); intro y hy; exact (den (hb i) (hu.trans_le hy.1)).ne'
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' huv hc ⟨hhigh,hlow⟩
    have hx0 := hu.trans_le hx.1
    refine ⟨anti hk,x,hx0,he,?_⟩
    intro s hs hne
    rw [← link a b hb hs, ← link a b hb (one_div_pos.mpr hx0), one_div_one_div, Real.exp_lt_exp]
    have hne' : 1/s ≠ x := by intro eq; apply hne; rw [← eq,one_div_one_div]
    dsimp only [A] at he
    rcases lt_or_gt_of_ne hne' with h|h
    · apply inc hb (one_div_pos.mpr hs) h; intro y hy; rw [← he]; exact anti hk (lt_trans (one_div_pos.mpr hs) hy.1) hx0 hy.2
    · apply dec hb hx0 h; intro y hy; rw [← he]; exact anti hk hx0 (hx0.trans hy.1) hy.1
  · constructor
    · rintro rfl u hu v hv huv
      have hk : 0 < k := by omega
      let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
      rw [← link a b hb hu, ← link a b hb hv, Real.exp_lt_exp]
      apply inc hb (one_div_pos.mpr hv) (one_div_lt_one_div_of_lt hu huv)
      intro y hy; simp only [Finset.univ_eq_empty, Finset.sum_empty]; exact Finset.sum_pos (fun i _ => div_pos (hb i) (den (hb i) ((one_div_pos.mpr hv).trans hy.1))) Finset.univ_nonempty
    · rintro rfl u hu v hv huv
      have hm : 0 < m := by omega
      let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
      rw [← link a b hb hu, ← link a b hb hv, Real.exp_lt_exp]
      apply dec hb (one_div_pos.mpr hv) (one_div_lt_one_div_of_lt hu huv)
      intro y _; simp [tailScore]; exact Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
