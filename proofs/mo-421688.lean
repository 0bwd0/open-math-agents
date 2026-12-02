import OMAStatements.S_mo_421688
import Mathlib

open Polynomial in
theorem OMA.aeval_expProd_aux (m : ℕ) (a : ℕ → ℤ) (z : ℂ) :
    aeval z (OMA.S_mo_421688.exponentProduct m a) = ∏ k ∈ Finset.range m, (1 + z ^ k) ^ (a k).toNat := by
  simp [OMA.S_mo_421688.exponentProduct, map_prod]

theorem OMA.zpow_split_aux (z : ℂ) (n : ℤ) : z ^ n = z ^ n.toNat * (z ^ (-n).toNat)⁻¹ := by
  rcases le_or_gt 0 n with h | h
  · have : (-n).toNat = 0 := by omega
    rw [this, pow_zero, inv_one, mul_one]
    conv_lhs => rw [← Int.toNat_of_nonneg h]
    exact zpow_natCast z _
  · have : n.toNat = 0 := by omega
    rw [this, pow_zero, one_mul]
    have h2 : n = -(((-n).toNat : ℕ) : ℤ) := by omega
    conv_lhs => rw [h2]
    rw [zpow_neg, zpow_natCast]

theorem OMA.factor_ne_zero_aux (m k : ℕ) (hm : 2 ≤ m) (hk : k < m) (h2 : 2 * k ≠ m) :
    (1 : ℂ) + Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m) ^ k ≠ 0 := by
  have hζ := Complex.isPrimitiveRoot_exp m (by omega)
  intro h
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m) ^ k = -1 := by
    linear_combination h
  have hk0 : k ≠ 0 := by
    intro hk0; rw [hk0, pow_zero] at h1; norm_num at h1
  have h3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / m) ^ (2 * k) = 1 := by
    rw [pow_mul', h1]; norm_num
  rw [hζ.pow_eq_one_iff_dvd] at h3
  obtain ⟨c, hc⟩ := h3
  rcases c with _ | _ | c
  · omega
  · omega
  · nlinarith

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_421688.main := by
  intro m a hm _hsum ζ
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  have hpos : 0 < m := by omega
  set P := ∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ (a k).toNat with hP
  set N := ∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ (-a k).toNat with hN
  have hprod : (∏ k ∈ Finset.range m, (1 + ζ ^ k) ^ a k) = P * N⁻¹ := by
    rw [hP, hN, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun k _ => OMA.zpow_split_aux _ _)
  have hdiff : aeval ζ (OMA.S_mo_421688.exponentProduct m a -
      OMA.S_mo_421688.exponentProduct m (fun k => -a k)) = P - N := by
    rw [map_sub, OMA.aeval_expProd_aux, OMA.aeval_expProd_aux]
  have hmin : minpoly ℤ ζ = cyclotomic m ℤ := (cyclotomic_eq_minpoly hζ hpos).symm
  have hint : IsIntegral ℤ ζ := hζ.isIntegral hpos
  have hdeg : (cyclotomic m ℤ).natDegree = m.totient := natDegree_cyclotomic m ℤ
  rw [hprod]
  constructor
  · intro h1
    have hN0 : N ≠ 0 := by
      intro h0; rw [h0, inv_zero, mul_zero] at h1; exact zero_ne_one h1
    have hPN : P = N := by
      field_simp at h1; exact h1
    refine ⟨?_, ?_⟩
    · intro k hk h2k
      by_contra hak
      have : P * N⁻¹ = 0 := by
        rw [← hprod]
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hk)
        have hz : (1 : ℂ) + ζ ^ k = 0 := by
          have hk2 : ζ ^ (2 * k) = 1 := by rw [h2k]; exact hζ.pow_eq_one
          have hk1 : ζ ^ k ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hk
          have : (ζ ^ k - 1) * (ζ ^ k + 1) = 0 := by
            have : (ζ ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hk2
            linear_combination this
          rcases mul_eq_zero.mp this with h | h
          · exact absurd (sub_eq_zero.mp h) hk1
          · linear_combination h
        rw [hz]; exact zero_zpow _ hak
      rw [this] at h1; exact zero_ne_one h1
    · intro j _
      have hd : cyclotomic m ℤ ∣ (OMA.S_mo_421688.exponentProduct m a -
          OMA.S_mo_421688.exponentProduct m (fun k => -a k)) := by
        rw [← hmin]
        apply minpoly.isIntegrallyClosed_dvd hint
        rw [hdiff, hPN, sub_self]
      have : OMA.S_mo_421688.relationRemainder m a = 0 :=
        (modByMonic_eq_zero_iff_dvd (cyclotomic.monic m ℤ)).mpr hd
      rw [this, coeff_zero]
  · rintro ⟨hz, hc⟩
    have hr : OMA.S_mo_421688.relationRemainder m a = 0 := by
      ext j
      rw [coeff_zero]
      rcases lt_or_ge j m.totient with hj | hj
      · exact hc j hj
      · apply coeff_eq_zero_of_degree_lt
        have := degree_modByMonic_lt (OMA.S_mo_421688.exponentProduct m a -
          OMA.S_mo_421688.exponentProduct m (fun k => -a k)) (cyclotomic.monic m ℤ)
        rw [degree_cyclotomic] at this
        unfold OMA.S_mo_421688.relationRemainder
        calc _ < (m.totient : WithBot ℕ) := this
          _ ≤ (j : WithBot ℕ) := by exact_mod_cast hj
    have hd := (modByMonic_eq_zero_iff_dvd (cyclotomic.monic m ℤ)).mp hr
    obtain ⟨q, hq⟩ := hd
    have hroot : aeval ζ (cyclotomic m ℤ) = 0 := by
      rw [← hmin]; exact minpoly.aeval ℤ ζ
    have hPN : P = N := by
      have := hdiff
      rw [hq, map_mul, hroot, zero_mul] at this
      exact (sub_eq_zero.mp this.symm)
    have hN0 : N ≠ 0 := by
      rw [hN, Finset.prod_ne_zero_iff]
      intro k hk
      by_cases h2k : 2 * k = m
      · rw [hz k (Finset.mem_range.mp hk) h2k]; simp
      · exact pow_ne_zero _ (OMA.factor_ne_zero_aux m k hm (Finset.mem_range.mp hk) h2k)
    rw [hPN, mul_inv_cancel₀ hN0]

