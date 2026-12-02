import OMAStatements.S_arxiv_2408_09589
import Mathlib

namespace OMA.W289b

theorem gibbs (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    -(x * Real.log x) ≤ -(x * Real.log y) + y - x := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp; linarith
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos h hy)
    rw [Real.log_div h.ne' hy.ne', inv_div] at h1
    have h2 : x * (1 - y / x) = x - y := by field_simp
    have h3 : x * (1 - y / x) ≤ x * (Real.log x - Real.log y) :=
      mul_le_mul_of_nonneg_left h1 h.le
    nlinarith

theorem sum_eq {n k : ℕ} (E : Finset (Finset (Fin n))) (hE : ∀ e ∈ E, e.card = k)
    (w : Finset (Fin n) → ℝ) (hw : OMA.S_arxiv_2408_09589.FractionalPerfect E w) :
    (k : ℝ) * ∑ e ∈ E, w e = n := by
  have h := hw.2
  have : ∑ v : Fin n, (∑ e ∈ E, if v ∈ e then w e else 0) = n := by
    simp [h]
  rw [Finset.sum_comm] at this
  rw [← this, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hE e he, nsmul_eq_mul]

end OMA.W289b

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_09589.main := by
  intro n k hn hk E hE w hw C hC hb
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  set N : ℝ := (n : ℝ) ^ (k - 1) with hN
  have hNp : 0 < N := pow_pos hnr _
  have hpos : ∀ e ∈ E, 0 < w e := fun e he =>
    lt_of_lt_of_le (inv_pos.mpr (mul_pos hC hNp)) (hb e he).1
  have hup : ∀ e ∈ E, Real.log (w e) + Real.log N ≤ Real.log C := by
    intro e he
    rw [← Real.log_mul (hpos e he).ne' hNp.ne']
    apply Real.log_le_log (mul_pos (hpos e he) hNp)
    have := (hb e he).2
    rw [le_div_iff₀ hNp] at this
    exact this
  have hlo : ∀ e ∈ E, -Real.log C ≤ Real.log (w e) + Real.log N := by
    intro e he
    rw [← Real.log_mul (hpos e he).ne' hNp.ne', ← Real.log_inv]
    apply Real.log_le_log (inv_pos.mpr hC)
    have := (hb e he).1
    rw [mul_inv] at this
    have h2 : C⁻¹ = (C⁻¹ * N⁻¹) * N := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right this hNp.le
  have hsw := OMA.W289b.sum_eq E hE w hw
  have bound : ∀ w' : {w // OMA.S_arxiv_2408_09589.FractionalPerfect E w},
      OMA.S_arxiv_2408_09589.entropy E w'.1 ≤
        OMA.S_arxiv_2408_09589.entropy E w + (2 * Real.log C / k) * n := by
    rintro ⟨v, hv⟩
    have hsv := OMA.W289b.sum_eq E hE v hv
    unfold OMA.S_arxiv_2408_09589.entropy
    have step : ∀ e ∈ E, -(v e * Real.log (v e)) ≤ -(w e * Real.log (w e)) +
        ((w e + v e) * Real.log C + (w e - v e) * (1 - Real.log N)) := by
      intro e he
      have g := OMA.W289b.gibbs (v e) (w e) (hv.1 e he) (hpos e he)
      have a1 := mul_le_mul_of_nonneg_left (hlo e he) (hv.1 e he)
      have a2 := mul_le_mul_of_nonneg_left (hup e he) (hpos e he).le
      nlinarith
    have hsum := Finset.sum_le_sum step
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    have e1 : ∑ e ∈ E, w e = n / k := by field_simp; linarith
    have e2 : ∑ e ∈ E, v e = n / k := by field_simp; linarith
    rw [e1, e2] at hsum
    have : (n / k + n / k : ℝ) * Real.log C = 2 * Real.log C / k * n := by ring
    rw [this, sub_self, zero_mul, add_zero] at hsum
    exact hsum
  have hle : OMA.S_arxiv_2408_09589.hypergraphEntropy E ≤
      OMA.S_arxiv_2408_09589.entropy E w + (2 * Real.log C / k) * n := by
    unfold OMA.S_arxiv_2408_09589.hypergraphEntropy
    apply csSup_le
    · exact ⟨_, ⟨⟨w, hw⟩, rfl⟩⟩
    · rintro _ ⟨w', rfl⟩
      exact bound w'
  linarith

