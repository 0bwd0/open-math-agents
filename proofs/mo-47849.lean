import OMAStatements.S_mo_47849
import Mathlib

open OMA.S_mo_47849

noncomputable def OMA.P286b.f : ℝ × ℝ → ℝ := fun q => -((2 * q.1 - 2 * q.2) ^ 2 + (2 * q.2 - 1) ^ 2)

def OMA.P286b.Q : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((0, 0), (1, 0))
  | 1 => ((1, 0), (1, 1))
  | 2 => ((1, 1), (2, 1))
  | 3 => ((2, 1), (2, 2))
  | 4 => ((2, 2), (1, 2))
  | 5 => ((1, 2), (1, 1))
  | 6 => ((1, 1), (0, 1))
  | _ => ((0, 1), (0, 0))

def OMA.P286b.w (k : ℕ) : (ℤ × ℤ) × (ℤ × ℤ) := OMA.P286b.Q (k % 8)

theorem OMA.P286b.diff : Differentiable ℝ OMA.P286b.f := by
  unfold OMA.P286b.f; fun_prop

theorem OMA.P286b.max (q : ℝ × ℝ) (hq : q ≠ ((1:ℝ)/2, (1:ℝ)/2)) :
    OMA.P286b.f q < OMA.P286b.f ((1:ℝ)/2, (1:ℝ)/2) := by
  unfold OMA.P286b.f
  simp only
  by_contra h
  apply hq
  have h1 : (2 * q.1 - 2 * q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * q.1 - 2 * q.2), sq_nonneg (2 * q.2 - 1)]
  have h2 : (2 * q.2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * q.1 - 2 * q.2), sq_nonneg (2 * q.2 - 1)]
  have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
  have h2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  ext <;> simp <;> linarith

theorem OMA.P286b.dir (q v : ℝ × ℝ) (d : ℝ)
    (hd : HasDerivAt (fun t : ℝ => OMA.P286b.f (q + t • v)) d 0) :
    fderiv ℝ OMA.P286b.f q v = d := by
  have hf : HasFDerivAt OMA.P286b.f (fderiv ℝ OMA.P286b.f q) q :=
    (OMA.P286b.diff q).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add q
  have hc := hf.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  exact hc.unique hd

theorem OMA.P286b.grad (q : ℝ × ℝ) (hq : q ≠ ((1:ℝ)/2, (1:ℝ)/2)) :
    fderiv ℝ OMA.P286b.f q ≠ 0 := by
  intro h0
  have e1 : fderiv ℝ OMA.P286b.f q ((1:ℝ), (0:ℝ)) = -(4 * (2 * q.1 - 2 * q.2)) := by
    apply OMA.P286b.dir
    have : (fun t : ℝ => OMA.P286b.f (q + t • ((1:ℝ), (0:ℝ))))
        = fun t => -((2 * (q.1 + t) - 2 * q.2) ^ 2 + (2 * q.2 - 1) ^ 2) := by
      funext t; simp [OMA.P286b.f]
    rw [this]
    have h := (((((hasDerivAt_id (0:ℝ)).const_add q.1).const_mul 2).sub_const (2 * q.2)).pow 2
      |>.add_const ((2 * q.2 - 1) ^ 2)).neg
    exact h.congr_deriv (by (norm_num; ring))
  have e2 : fderiv ℝ OMA.P286b.f q ((0:ℝ), (1:ℝ)) = 4 * (2 * q.1 - 2 * q.2) - 4 * (2 * q.2 - 1) := by
    apply OMA.P286b.dir
    have : (fun t : ℝ => OMA.P286b.f (q + t • ((0:ℝ), (1:ℝ))))
        = fun t => -((2 * q.1 - 2 * (q.2 + t)) ^ 2 + (2 * (q.2 + t) - 1) ^ 2) := by
      funext t; simp [OMA.P286b.f]
    rw [this]
    have ha := ((((hasDerivAt_id (0:ℝ)).const_add q.2).const_mul 2).const_sub (2 * q.1)).pow 2
    have hb := ((((hasDerivAt_id (0:ℝ)).const_add q.2).const_mul 2).sub_const 1).pow 2
    have h := (ha.add hb).neg
    exact h.congr_deriv (by (norm_num; ring))
  rw [h0] at e1 e2
  simp at e1 e2
  apply hq
  ext <;> simp <;> linarith

theorem OMA.P286b.conv (c : ℝ) : StrictConvex ℝ {q : ℝ × ℝ | c ≤ OMA.P286b.f q} := by
  intro x hx y hy hxy a b ha hb hab
  have hopen : IsOpen {q : ℝ × ℝ | c < OMA.P286b.f q} :=
    isOpen_lt continuous_const OMA.P286b.diff.continuous
  have hsub : {q : ℝ × ℝ | c < OMA.P286b.f q} ⊆ interior {q : ℝ × ℝ | c ≤ OMA.P286b.f q} :=
    interior_maximal (fun q (hq : c < OMA.P286b.f q) => (le_of_lt hq : c ≤ OMA.P286b.f q)) hopen
  apply hsub
  · simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hQ : 0 < (2 * (x.1 - y.1) - 2 * (x.2 - y.2)) ^ 2 + (2 * (x.2 - y.2)) ^ 2 := by
      by_contra hn
      apply hxy
      have h1 : (2 * (x.1 - y.1) - 2 * (x.2 - y.2)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * (x.1 - y.1) - 2 * (x.2 - y.2)), sq_nonneg (2 * (x.2 - y.2))]
      have h2 : (2 * (x.2 - y.2)) ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * (x.1 - y.1) - 2 * (x.2 - y.2)), sq_nonneg (2 * (x.2 - y.2))]
      have h1' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      have h2' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      ext <;> linarith
    have hid : OMA.P286b.f (a • x + b • y) = a * OMA.P286b.f x + b * OMA.P286b.f y
        + a * b * ((2 * (x.1 - y.1) - 2 * (x.2 - y.2)) ^ 2 + (2 * (x.2 - y.2)) ^ 2) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp [OMA.P286b.f]; ring
    rw [hid]
    have hab' : 0 < a * b := mul_pos ha hb
    have e1 := mul_le_mul_of_nonneg_left hx ha.le
    have e2 := mul_le_mul_of_nonneg_left hy hb.le
    have e3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith [mul_pos hab' hQ]

theorem OMA.P286b.step (k : ℕ) : IsStep 2 OMA.P286b.f (OMA.P286b.w k) (OMA.P286b.w (k + 1)) := by
  unfold OMA.P286b.w
  rw [Nat.add_mod]
  have hr : k % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize k % 8 = r at hr
  interval_cases r <;>
    simp [IsStep, OMA.P286b.Q, dirs, inBox, cwRank, toR, OMA.P286b.f] <;> norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47849.main) := by
  intro h
  have hm : (0 < ((1:ℝ)/2, (1:ℝ)/2).1 ∧ ((1:ℝ)/2, (1:ℝ)/2).1 < ((2:ℕ):ℝ) ∧
      0 < ((1:ℝ)/2, (1:ℝ)/2).2 ∧ ((1:ℝ)/2, (1:ℝ)/2).2 < ((2:ℕ):ℝ)) := by norm_num
  obtain ⟨i, j, hset, -⟩ := h 2 OMA.P286b.f ((1:ℝ)/2, (1:ℝ)/2) hm OMA.P286b.max OMA.P286b.diff
    OMA.P286b.grad OMA.P286b.conv OMA.P286b.w (by simp [OMA.P286b.w, OMA.P286b.Q, dirs])
    OMA.P286b.step 0 8 (by norm_num) (by simp [OMA.P286b.w])
  have h00 : ((0:ℤ), (0:ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (OMA.P286b.w k).2} :=
    ⟨7, by norm_num, by simp [OMA.P286b.w, OMA.P286b.Q]⟩
  have h22 : ((2:ℤ), (2:ℤ)) ∈ {x | ∃ k, 0 ≤ k ∧ x = (OMA.P286b.w k).2} :=
    ⟨3, by norm_num, by simp [OMA.P286b.w, OMA.P286b.Q]⟩
  rw [hset] at h00 h22
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h00 h22
  omega
