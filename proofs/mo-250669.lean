import OMAStatements.S_mo_250669
import Mathlib

open OMA.S_mo_250669

private lemma sum_three_weights {n : ℕ} (i0 i1 i2 : Fin n)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (c0 c1 c2 : ℝ) (f : Fin n → ℝ) :
    (∑ i : Fin n, (if i = i0 then c0 else if i = i1 then c1 else if i = i2 then c2 else 0) * f i) =
      c0 * f i0 + c1 * f i1 + c2 * f i2 := by
  have hpt : ∀ i : Fin n,
      (if i = i0 then c0 else if i = i1 then c1 else if i = i2 then c2 else 0) * f i =
        (if i = i0 then c0 * f i0 else 0) + (if i = i1 then c1 * f i1 else 0) +
          (if i = i2 then c2 * f i2 else 0) := by
    intro i
    by_cases h0 : i = i0
    · subst h0; simp [h01, h02]
    · by_cases h1 : i = i1
      · subst h1; simp [h01.symm, h12]
      · by_cases h2 : i = i2
        · subst h2; simp [h02.symm, h12.symm]
        · simp [h0, h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_pos]

private lemma exists_three_coeffs (x0 x1 x2 y0 y1 y2 : ℝ) (hxy : x0 ^ 2 + y0 ^ 2 = 1) :
    ∃ c0 c1 c2 : ℝ, (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      c0 * x0 + c1 * x1 + c2 * x2 = 0 ∧
      c0 * y0 + c1 * y1 + c2 * y2 = 0 := by
  set d0 := x1 * y2 - y1 * x2
  set d1 := x2 * y0 - y2 * x0
  set d2 := x0 * y1 - y0 * x1
  by_cases hd : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0
  · refine ⟨d0, d1, d2, hd, ?_, ?_⟩ <;> dsimp [d0, d1, d2] <;> ring
  · simp only [not_or, not_ne_iff] at hd
    have hd2 : x0 * y1 - y0 * x1 = 0 := hd.2.2
    by_cases hx0 : x0 = 0
    · have hy0 : y0 ≠ 0 := by
        intro hy
        rw [hx0, hy] at hxy
        norm_num at hxy
      refine ⟨y1, -y0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hy0)), ?_, ?_⟩
      · linarith
      · ring
    · refine ⟨x1, -x0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hx0)), ?_, ?_⟩
      · ring
      · linarith

theorem OMA.solution : type_of% @OMA.S_mo_250669.main := by
  intro n hn ω θ hinj
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  obtain ⟨c0, c1, c2, hcne, hcos, hsin⟩ := exists_three_coeffs
    (Real.cos (θ i0)) (Real.cos (θ i1)) (Real.cos (θ i2))
    (Real.sin (θ i0)) (Real.sin (θ i1)) (Real.sin (θ i2))
    (Real.cos_sq_add_sin_sq (θ i0))
  let a : Fin n → ℝ := fun i =>
    if i = i0 then c0 else if i = i1 then c1 else if i = i2 then c2 else 0
  have ha_cos : ∑ i : Fin n, a i * Real.cos (θ i) = 0 := by
    rw [sum_three_weights i0 i1 i2 h01 h02 h12 c0 c1 c2 (fun i => Real.cos (θ i))]
    exact hcos
  have ha_sin : ∑ i : Fin n, a i * Real.sin (θ i) = 0 := by
    rw [sum_three_weights i0 i1 i2 h01 h02 h12 c0 c1 c2 (fun i => Real.sin (θ i))]
    exact hsin
  have hsig : signal n ω θ a = signal n ω θ 0 := by
    ext t
    simp only [signal, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    have hterm : ∀ i : Fin n, a i * Real.cos (ω * t + θ i) =
        Real.cos (ω * t) * (a i * Real.cos (θ i)) -
          Real.sin (ω * t) * (a i * Real.sin (θ i)) := by
      intro i
      rw [Real.cos_add]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ha_cos, ha_sin, mul_zero, sub_zero]
  have ha0 : a = 0 := hinj hsig
  rcases hcne with h0 | h1 | h2
  · have : a i0 = 0 := congrFun ha0 i0
    simp [a] at this
    exact h0 this
  · have : a i1 = 0 := congrFun ha0 i1
    simp [a, h01.symm] at this
    exact h1 this
  · have : a i2 = 0 := congrFun ha0 i2
    simp [a, h02.symm, h12.symm] at this
    exact h2 this
