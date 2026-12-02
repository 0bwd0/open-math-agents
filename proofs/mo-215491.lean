import OMAStatements.S_mo_215491
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_215491.main := by
  have hI : ∀ y z : ℝ, 0 ≤ y → y ≤ 1 → 0 < z → (0 ≤ y ^ z ∧ y ^ z ≤ 1) := fun y z h0 h1 hz =>
    ⟨Real.rpow_nonneg h0 z, Real.rpow_le_one h0 h1 hz.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp0 hp1 x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hD : p ≤ 1 - (1 - p) * x := by nlinarith
    have hDp : 0 < 1 - (1 - p) * x := by linarith
    have hmem : OMA.S_mo_215491.A1 p x ∈ Set.Icc (0:ℝ) 1 := by
      unfold OMA.S_mo_215491.A1
      constructor
      · exact div_nonneg (by linarith) hDp.le
      · rw [div_le_one hDp]; nlinarith
    refine ⟨hmem, ?_⟩
    unfold OMA.S_mo_215491.A1
    have h2 : 1 - (1 - p) * ((1 - x) / (1 - (1 - p) * x)) = p / (1 - (1 - p) * x) := by
      field_simp; ring
    rw [h2]
    have h3 : 1 - (1 - x) / (1 - (1 - p) * x) = p * x / (1 - (1 - p) * x) := by
      rw [eq_div_iff hDp.ne', sub_mul, div_mul_cancel₀ _ hDp.ne']; ring
    rw [h3, div_div_div_cancel_right₀ hDp.ne', mul_div_cancel_left₀ x hp0.ne']
  · intro n hn x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hn' : n ≠ 0 := hn.ne'
    obtain ⟨hu0, hu1⟩ := hI (1 - x) (1 / n) (by linarith) (by linarith) (by positivity)
    obtain ⟨hv0, hv1⟩ := hI (1 - (1 - x) ^ (1 / n)) n (by linarith) (by linarith) hn
    refine ⟨⟨by unfold OMA.S_mo_215491.A2; linarith, by unfold OMA.S_mo_215491.A2; linarith⟩, ?_⟩
    unfold OMA.S_mo_215491.A2
    have e1 : 1 - (1 - (1 - (1 - x) ^ (1 / n)) ^ n) = (1 - (1 - x) ^ (1 / n)) ^ n := by ring
    rw [e1, one_div, Real.rpow_rpow_inv (by rw [← one_div]; linarith) hn', ← one_div]
    have e2 : 1 - (1 - (1 - x) ^ (1 / n)) = (1 - x) ^ (1 / n) := by ring
    rw [e2, one_div, Real.rpow_inv_rpow (by linarith) hn']
    ring
  · intro n hn x hx
    obtain ⟨hx0, hx1⟩ := hx
    have hn' : n ≠ 0 := hn.ne'
    obtain ⟨hu0, hu1⟩ := hI x n hx0 hx1 hn
    obtain ⟨hv0, hv1⟩ := hI (1 - x ^ n) (1 / n) (by linarith) (by linarith) (by positivity)
    refine ⟨⟨hv0, hv1⟩, ?_⟩
    unfold OMA.S_mo_215491.A3
    rw [one_div, Real.rpow_inv_rpow (by linarith) hn']
    have e : 1 - (1 - x ^ n) = x ^ n := by ring
    rw [e, Real.rpow_rpow_inv hx0 hn']
