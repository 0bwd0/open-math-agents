import OMAStatements.S_mo_365164
import Mathlib

namespace OMA.P231c

open MeasureTheory

def box (d : ℕ) : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d => Set.Icc (-Real.pi) Real.pi)

noncomputable def ee {d : ℕ} (m : Fin d → ℤ) (k : Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((m j : ℤ) : ℂ))

noncomputable def SS {d : ℕ} (k : Fin d → ℝ) : ℝ := 2 * ∑ j, Real.cos (k j)

noncomputable def II {d : ℕ} (n : ℕ) (m : Fin d → ℤ) : ℂ :=
  ∫ k in box d, ee m k * ((SS k : ℝ) : ℂ) ^ n

theorem box_meas (d : ℕ) : MeasurableSet (box d) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

theorem box_cpt (d : ℕ) : IsCompact (box d) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

theorem ee_cont {d : ℕ} (m : Fin d → ℤ) : Continuous (ee m) := by
  unfold ee; fun_prop

theorem SS_cont (d : ℕ) : Continuous (SS (d := d)) := by
  unfold SS; fun_prop

theorem intOn {d : ℕ} {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) : IntegrableOn f (box d) :=
  hf.continuousOn.integrableOn_compact (box_cpt d)

theorem one_d (m : ℤ) (hm : m ≠ 0) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, Complex.exp (Complex.I * (t : ℂ) * (m : ℂ)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have h1 : ∀ t : ℝ, Complex.exp (Complex.I * (t : ℂ) * (m : ℂ)) =
      Complex.exp ((Complex.I * (m : ℂ)) * (t : ℂ)) := by intro t; ring_nf
  simp_rw [h1]
  have hc : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hm)
  rw [integral_exp_mul_complex hc]
  have h2 : Complex.exp (Complex.I * (m : ℂ) * ((Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
    rw [show Complex.I * (m : ℂ) * ((Real.pi : ℝ) : ℂ) =
        Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
          push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [h2, sub_self, zero_div]

theorem base {d : ℕ} (m : Fin d → ℤ) (hm : m ≠ 0) : ∫ k in box d, ee m k = 0 := by
  have h1 : ∀ k : Fin d → ℝ, ee m k =
      ∏ j, (fun (j : Fin d) (t : ℝ) => Complex.exp (Complex.I * (t : ℂ) * (m j : ℂ))) j (k j) := by
    intro k; unfold ee; rw [Finset.mul_sum, Complex.exp_sum]
    apply Finset.prod_congr rfl; intro j _; ring_nf
  simp_rw [h1]
  unfold box
  rw [volume_pi, Measure.restrict_pi_pi]
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra h; push Not at h; exact hm (funext h)
  exact (integral_fintype_prod_eq_prod
    (fun (j : Fin d) (t : ℝ) => Complex.exp (Complex.I * (t : ℂ) * (m j : ℂ)))).trans
    (Finset.prod_eq_zero (Finset.mem_univ j) (one_d (m j) hj))

theorem ee_shift {d : ℕ} (m : Fin d → ℤ) (k : Fin d → ℝ) (j : Fin d) (s : ℤ) :
    ee (m + Pi.single j s) k = ee m k * Complex.exp (Complex.I * (k j : ℂ) * (s : ℂ)) := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  have : ∑ i, ((k i : ℝ) : ℂ) * (((Pi.single j s : Fin d → ℤ) i : ℤ) : ℂ) = (k j : ℂ) * (s : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · simp
  rw [this]; ring

theorem cos_c (x : ℝ) : ((2 * Real.cos x : ℝ) : ℂ) =
    Complex.exp (Complex.I * (x : ℂ) * ((1 : ℤ) : ℂ)) +
      Complex.exp (Complex.I * (x : ℂ) * ((-1 : ℤ) : ℂ)) := by
  push_cast
  rw [Complex.cos, mul_one, mul_neg_one, show (x : ℂ) * Complex.I = Complex.I * x by ring,
    show -(x : ℂ) * Complex.I = -(Complex.I * x) by ring]
  ring

theorem step {d : ℕ} (n : ℕ) (m : Fin d → ℤ) :
    II (n + 1) m = ∑ j, (II n (m + Pi.single j 1) + II n (m + Pi.single j (-1))) := by
  unfold II
  have hpt : ∀ k : Fin d → ℝ, ee m k * ((SS k : ℝ) : ℂ) ^ (n + 1) =
      ∑ j, (ee (m + Pi.single j 1) k * ((SS k : ℝ) : ℂ) ^ n +
        ee (m + Pi.single j (-1)) k * ((SS k : ℝ) : ℂ) ^ n) := by
    intro k
    simp only [ee_shift]
    have : ((SS k : ℝ) : ℂ) = ∑ j, (Complex.exp (Complex.I * (k j : ℂ) * ((1 : ℤ) : ℂ)) +
        Complex.exp (Complex.I * (k j : ℂ) * ((-1 : ℤ) : ℂ))) := by
      unfold SS
      rw [Finset.mul_sum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun j _ => cos_c (k j))
    rw [pow_succ]
    generalize ((SS k : ℝ) : ℂ) ^ n = T
    rw [this, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  simp_rw [hpt]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl; intro j _
    rw [integral_add]
    · exact intOn ((ee_cont _).mul ((Complex.continuous_ofReal.comp (SS_cont d)).pow n))
    · exact intOn ((ee_cont _).mul ((Complex.continuous_ofReal.comp (SS_cont d)).pow n))
  · intro j _
    exact intOn (((ee_cont _).mul ((Complex.continuous_ofReal.comp (SS_cont d)).pow n)).add
      ((ee_cont _).mul ((Complex.continuous_ofReal.comp (SS_cont d)).pow n)))

theorem vanish {d : ℕ} : ∀ (n : ℕ) (m : Fin d → ℤ), (∃ j, (n : ℤ) < |m j|) → II n m = 0 := by
  intro n
  induction n with
  | zero =>
    intro m ⟨j, hj⟩
    unfold II
    simp only [pow_zero, mul_one]
    apply base
    intro h
    rw [h] at hj
    simp at hj
  | succ n ih =>
    intro m ⟨j, hj⟩
    rw [step]
    apply Finset.sum_eq_zero
    intro i _
    have key : ∀ s : ℤ, |s| ≤ 1 → (n : ℤ) < |(m + Pi.single i s : Fin d → ℤ) j| := by
      intro s hs
      simp only [Pi.add_apply]
      have hb : |(Pi.single i s : Fin d → ℤ) j| ≤ 1 := by
        by_cases hij : j = i
        · subst hij; simpa using hs
        · simp [Pi.single_apply, hij]
      have := abs_sub_abs_le_abs_sub (m j) (-(Pi.single i s : Fin d → ℤ) j)
      rw [sub_neg_eq_add, abs_neg] at this
      push_cast at hj
      linarith
    rw [ih _ ⟨j, key 1 (by norm_num)⟩, ih _ ⟨j, key (-1) (by norm_num)⟩, add_zero]

theorem geo (a s : ℂ) (ha : a ≠ 0) (has : a - s ≠ 0) : ∀ N : ℕ,
    1 / (a - s) = ∑ n ∈ Finset.range N, s ^ n / a ^ (n + 1) + (s / a) ^ N / (a - s) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, Finset.sum_range_succ, add_assoc]
    congr 1
    rw [div_pow, div_pow]
    field_simp
    ring


theorem SS_abs {d : ℕ} (k : Fin d → ℝ) : |SS k| ≤ 2 * d := by
  unfold SS
  rw [abs_mul, abs_two]
  have : |∑ j, Real.cos (k j)| ≤ d := by
    calc |∑ j, Real.cos (k j)| ≤ ∑ j, |Real.cos (k j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin d, (1 : ℝ) := Finset.sum_le_sum (fun j _ => Real.abs_cos_le_one _)
      _ = d := by simp
  linarith

theorem gamS {d : ℕ} (p : ℝ) (k : Fin d → ℝ) :
    OMA.S_mo_365164.gam k + p = (2 * d + p) - SS k := by
  unfold OMA.S_mo_365164.gam SS
  rw [Finset.sum_sub_distrib]
  simp
  ring

theorem vol_box (d : ℕ) : (volume (box d)).toReal = (2 * Real.pi) ^ d := by
  unfold box
  rw [volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring_nf

theorem vol_box_lt (d : ℕ) : volume (box d) < ⊤ := (box_cpt d).measure_lt_top

theorem norm_ee {d : ℕ} (m : Fin d → ℤ) (k : Fin d → ℝ) : ‖ee m k‖ = 1 := by
  unfold ee
  have : Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((m j : ℤ) : ℂ) =
      ((∑ j, k j * (m j : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem mainBound {d : ℕ} (p : ℝ) (hp : 0 < p) (z : Fin d → ℤ) (N : ℕ)
    (hN : ∀ n < N, ∃ j, (n : ℤ) < |z j|) :
    ‖∫ k in box d, ee z k / (((2 * d + p) - SS k : ℝ) : ℂ)‖ ≤
      ((2 * d) / (2 * d + p)) ^ N / p * (2 * Real.pi) ^ d := by
  set A : ℝ := 2 * d + p with hA
  have hApos : 0 < A := by positivity
  have hpos : ∀ k : Fin d → ℝ, p ≤ A - SS k := by
    intro k; have := SS_abs k; have := le_abs_self (SS k); linarith
  have hcont : Continuous (fun k : Fin d → ℝ => ((A - SS k : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (SS_cont d))
  have hne : ∀ k : Fin d → ℝ, ((A - SS k : ℝ) : ℂ) ≠ 0 := by
    intro k; exact_mod_cast (show A - SS k ≠ 0 by linarith [hpos k])
  have hpt : ∀ k : Fin d → ℝ, ee z k / ((A - SS k : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ee z k * ((SS k : ℝ) : ℂ) ^ n / (A : ℂ) ^ (n + 1) +
        ee z k * (((SS k : ℝ) : ℂ) / (A : ℂ)) ^ N / ((A - SS k : ℝ) : ℂ) := by
    intro k
    have hg := geo (A : ℂ) ((SS k : ℝ) : ℂ) (by exact_mod_cast hApos.ne')
      (by have := hne k; push_cast at this; exact this) N
    rw [div_eq_mul_one_div, show ((A - SS k : ℝ) : ℂ) = (A : ℂ) - ((SS k : ℝ) : ℂ) by push_cast; ring,
      hg, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro n _; ring
    · ring
  simp_rw [hpt]
  have hint1 : ∀ n ∈ Finset.range N, IntegrableOn
      (fun k => ee z k * ((SS k : ℝ) : ℂ) ^ n / (A : ℂ) ^ (n + 1)) (box d) := by
    intro n _
    exact intOn (((ee_cont z).mul ((Complex.continuous_ofReal.comp (SS_cont d)).pow n)).div_const _)
  have hint2 : IntegrableOn
      (fun k => ee z k * (((SS k : ℝ) : ℂ) / (A : ℂ)) ^ N / ((A - SS k : ℝ) : ℂ)) (box d) := by
    apply intOn
    exact ((ee_cont z).mul (((Complex.continuous_ofReal.comp (SS_cont d)).div_const _).pow N)).div
      hcont hne
  rw [integral_add (integrable_finsetSum _ hint1) hint2, integral_finsetSum _ hint1]
  have hzero : ∑ n ∈ Finset.range N, ∫ k in box d, ee z k * ((SS k : ℝ) : ℂ) ^ n / (A : ℂ) ^ (n + 1)
      = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [integral_div]
    have := vanish n z (hN n (Finset.mem_range.mp hn))
    unfold II at this
    rw [this, zero_div]
  rw [hzero, zero_add, ← vol_box d]
  apply norm_setIntegral_le_of_norm_le_const (vol_box_lt d)
  intro k _
  rw [norm_div, norm_mul, norm_pow, norm_div, norm_ee, one_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hApos, abs_of_pos (by linarith [hpos k] : 0 < A - SS k)]
  have h1 : (|SS k| / A) ^ N ≤ (2 * d / A) ^ N :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (SS_abs k) hApos.le) N
  calc (|SS k| / A) ^ N / (A - SS k) ≤ (2 * d / A) ^ N / (A - SS k) :=
        div_le_div_of_nonneg_right h1 (by linarith [hpos k])
    _ ≤ (2 * d / A) ^ N / p := div_le_div_of_nonneg_left (by positivity) hp (hpos k)

theorem box_neg {d : ℕ} (k : Fin d → ℝ) : -k ∈ box d ↔ k ∈ box d := by
  unfold box
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, Pi.neg_apply, forall_const]
  constructor
  · intro h i; have := h i; constructor <;> linarith [this.1, this.2]
  · intro h i; have := h i; constructor <;> linarith [this.1, this.2]

theorem Greal (d : ℕ) (p : ℝ) (z : Fin d → ℤ) : (OMA.S_mo_365164.G d p z).im = 0 := by
  set F : (Fin d → ℝ) → ℂ := fun k =>
    Complex.exp (Complex.I * ∑ j, ((k j : ℝ) : ℂ) * ((z j : ℤ) : ℂ)) /
      ((OMA.S_mo_365164.gam k + p : ℝ) : ℂ) / (((2 * Real.pi) ^ d : ℝ) : ℂ) with hF
  have hG : OMA.S_mo_365164.G d p z = ∫ k in box d, F k := rfl
  have hc : ∀ k, (starRingEnd ℂ) (F k) = F (-k) := by
    intro k
    simp only [hF, map_div₀, ← Complex.exp_conj, map_mul, map_sum, Complex.conj_I,
      Complex.conj_ofReal, map_intCast]
    have hg : OMA.S_mo_365164.gam (-k) = OMA.S_mo_365164.gam k := by
      unfold OMA.S_mo_365164.gam; simp [Real.cos_neg]
    rw [hg]
    congr 3
    simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib]
    ring
  have hsym : ∫ k in box d, F (-k) = ∫ k in box d, F k := by
    rw [← integral_indicator (box_meas d), ← integral_indicator (box_meas d)]
    have : (box d).indicator (fun k => F (-k)) = fun k => (box d).indicator F (-k) := by
      funext k
      by_cases hk : k ∈ box d
      · rw [Set.indicator_of_mem hk, Set.indicator_of_mem ((box_neg k).mpr hk)]
      · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem (fun h => hk ((box_neg k).mp h))]
    rw [this, integral_neg_eq_self]
  have : (starRingEnd ℂ) (OMA.S_mo_365164.G d p z) = OMA.S_mo_365164.G d p z := by
    rw [hG, ← integral_conj]
    simp_rw [hc]
    exact hsym
  exact Complex.conj_eq_iff_im.mp this

theorem Gform (d : ℕ) (p : ℝ) (z : Fin d → ℤ) : OMA.S_mo_365164.G d p z =
    (∫ k in box d, ee z k / (((2 * d + p) - SS k : ℝ) : ℂ)) / (((2 * Real.pi) ^ d : ℝ) : ℂ) := by
  rw [← integral_div]
  unfold OMA.S_mo_365164.G
  congr 1
  funext k
  rw [gamS]
  rfl

end OMA.P231c

theorem OMA.solution : type_of% @OMA.S_mo_365164.main := by
  intro d p hp
  set A : ℝ := 2 * d + p with hA
  have hApos : 0 < A := by positivity
  have hB : 0 < 2 * (d : ℝ) + p / 2 := by positivity
  set α : ℝ := Real.log (A / (2 * d + p / 2)) with hα
  have hαpos : 0 < α := Real.log_pos (by rw [one_lt_div hB]; linarith)
  refine ⟨1 / p, α, by positivity, hαpos, ?_⟩
  intro x y
  set z := x - y with hz
  set N : ℕ := Finset.univ.sup (fun j => (z j).natAbs) with hNdef
  have hN : ∀ n < N, ∃ j, (n : ℤ) < |z j| := by
    intro n hn
    have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [hNdef, h, Finset.sup_empty] at hn
      exact Nat.not_lt_zero _ hn
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup _ hne (fun j => (z j).natAbs)
    refine ⟨j, ?_⟩
    rw [← Int.natCast_natAbs]
    rw [hNdef, hj] at hn
    exact_mod_cast hn
  have hzN : ‖z‖ ≤ N := by
    apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
    intro j
    have h := Finset.le_sup (f := fun j => (z j).natAbs) (Finset.mem_univ j)
    have h2 : |z j| ≤ (N : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast h
    rw [Int.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast h2
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  have hGb : ‖OMA.S_mo_365164.G d p z‖ ≤ ((2 * d) / A) ^ N / p := by
    rw [OMA.P231c.Gform, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi,
      div_le_iff₀ hpi]
    exact OMA.P231c.mainBound p hp z N hN
  have hr : (2 * d) / A ≤ Real.exp (-α) := by
    rw [hα, Real.exp_neg, Real.exp_log (div_pos hApos hB), inv_div]
    exact div_le_div_of_nonneg_right (by linarith) hApos.le
  have hpow : ((2 * d) / A) ^ N ≤ Real.exp (-α * ‖z‖) := by
    calc ((2 * d) / A) ^ N ≤ Real.exp (-α) ^ N := pow_le_pow_left₀ (by positivity) hr N
      _ = Real.exp (-α * N) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-α * ‖z‖) := Real.exp_le_exp.mpr (by nlinarith)
  have h1 : ‖OMA.S_mo_365164.G d p z‖ ≤ 1 / p * Real.exp (-α * ‖z‖) := by
    calc ‖OMA.S_mo_365164.G d p z‖ ≤ ((2 * d) / A) ^ N / p := hGb
      _ ≤ Real.exp (-α * ‖z‖) / p := div_le_div_of_nonneg_right hpow hp.le
      _ = 1 / p * Real.exp (-α * ‖z‖) := by ring
  refine ⟨OMA.P231c.Greal d p z, h1, h1.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  nlinarith [norm_nonneg z]

