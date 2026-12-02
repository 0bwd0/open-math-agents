import OMAStatements.S_mo_334644
import Mathlib

open Polynomial

theorem qdiff_aux {K : Type*} [Field K] (g : K) (e : ℕ) :
    C g * (X - C (g ^ e)) * (∏ i ∈ Finset.range (e + 1), (X - C (g ^ i))).comp (C g * X) =
      C (g ^ (e + 1)) * (C g * X - 1) * ∏ i ∈ Finset.range (e + 1), (X - C (g ^ i)) := by
  have h1 : (∏ i ∈ Finset.range (e + 1), (X - C (g ^ i))).comp (C g * X) =
      (C g * X - 1) * (C g ^ e * ∏ i ∈ Finset.range e, (X - C (g ^ i))) := by
    rw [Polynomial.prod_comp, Finset.prod_range_succ']
    simp only [sub_comp, X_comp, C_comp, pow_zero, map_one, one_comp]
    rw [mul_comm]
    congr 1
    rw [show C g ^ e = ∏ _i ∈ Finset.range e, C g by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [pow_succ, C_mul]
    ring
  rw [h1, Finset.prod_range_succ]
  simp only [map_pow]
  ring

theorem alg_aux {K : Type*} [Field K] (β γ c g p A B C D : K) (hβ : β ≠ 0) (hg : g ≠ 0)
    (hg1 : g ≠ 1) (hG : g ^ 3 * p ≠ 1) (hp : p ≠ 0) (hD1 : D - 1 ≠ 0)
    (hD0 : D ≠ 0) (hDp : D + 1 ≠ 0)
    (o3 : β * D = c) (o2 : β * A * (D - 1) + γ * D = c * A)
    (o1 : β * B * (D - 2) + γ * A * (D - 1) = c * B)
    (o0 : β * C * (D - 3) + γ * B * (D - 2) = c * C)
    (q2 : g * (A * (g ^ 2 * p) - g ^ 2 * p * (g ^ 3 * p)) = g ^ 3 * p * (g * A - 1))
    (q1 : g * (B * (g * p) - g ^ 2 * p * (A * (g ^ 2 * p))) = g ^ 3 * p * (g * B - A))
    (q0 : g * (C * p - g ^ 2 * p * (B * (g * p))) = g ^ 3 * p * (g * C - B)) : False := by
  have q2' : A * (1 - g) = g ^ 3 * p - 1 := by
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hg) hp) ?_
    linear_combination q2
  have q1' : B * (1 - g ^ 2) = A * (g ^ 3 * p - g) := by
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hg) hp) ?_
    linear_combination q1
  have q0' : C * (1 - g ^ 3) = B * (g ^ 3 * p - g ^ 2) := by
    refine mul_left_cancel₀ (mul_ne_zero hg hp) ?_
    linear_combination q0
  subst o3
  have o2' : γ * D = β * A := by linear_combination o2
  have o1' : γ * A * (D - 1) = 2 * β * B := by linear_combination o1
  have o0' : γ * B * (D - 2) = 3 * β * C := by linear_combination o0
  have hGm : g ^ 3 * p - 1 ≠ 0 := sub_ne_zero.mpr hG
  have hγ : γ ≠ 0 := by
    rintro rfl
    have hA : A = 0 := by
      have : β * A = 0 := by linear_combination -o2'
      exact (mul_eq_zero.mp this).resolve_left hβ
    apply hGm; rw [← q2', hA, zero_mul]
  have hA : A ≠ 0 := by
    intro hA; apply mul_ne_zero hγ hD0; rw [o2', hA, mul_zero]
  have hB : B ≠ 0 := by
    intro hB; apply mul_ne_zero (mul_ne_zero hγ hA) hD1; rw [o1', hB, mul_zero]
  have E1 : γ * D * (1 - g) = β * (g ^ 3 * p - 1) := by
    linear_combination (1 - g) * o2' + β * q2'
  have E2 : γ * (D - 1) * (1 - g ^ 2) = 2 * β * (g ^ 3 * p - g) := by
    refine mul_left_cancel₀ hA ?_
    linear_combination (1 - g ^ 2) * o1' + 2 * β * q1'
  have E3 : γ * (D - 2) * (1 - g ^ 3) = 3 * β * (g ^ 3 * p - g ^ 2) := by
    refine mul_left_cancel₀ hB ?_
    linear_combination (1 - g ^ 3) * o0' + 3 * β * q0'
  have hg1' : 1 - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hg1)
  have u1 : γ * ((D - 1) * (1 + g) - 2 * D) = 2 * β := by
    refine mul_left_cancel₀ hg1' ?_
    linear_combination E2 - 2 * E1
  have u2 : γ * ((D - 2) * (1 + g + g ^ 2) - 3 * D) = 3 * β * (1 + g) := by
    refine mul_left_cancel₀ hg1' ?_
    linear_combination E3 - 3 * E1
  have fin : γ * (D + 1) * (g - 1) ^ 2 = 0 := by
    linear_combination 3 * (1 + g) * u1 - 2 * u2
  exact mul_ne_zero (mul_ne_zero hγ hDp) (pow_ne_zero 2 (sub_ne_zero.mpr hg1)) fin

theorem OMA.solution : type_of% @OMA.S_mo_334644.main := by
  intro K _ _ g hg horder d m hd hm hmd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 5 := ⟨d - 5, by omega⟩
  intro f
  have hfm : f.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hfdeg : f.natDegree = k + 5 := by
    show (∏ i ∈ Finset.range (k + 5), (X - C (g ^ i))).natDegree = k + 5
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _),
      Finset.sum_congr rfl (fun i _ => natDegree_X_sub_C (g ^ i))]
    simp
  have hf0 : f ≠ 0 := hfm.ne_zero
  have hflead : f.coeff (k + 5) = 1 := by
    have := hfm.coeff_natDegree; rwa [hfdeg] at this
  have hfhi : ∀ j, k + 5 < j → f.coeff j = 0 := fun j hj =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  constructor
  · exact ⟨1, one_ne_zero, natDegree_one, fun k h1 h2 => by omega⟩
  rintro q ⟨Q, hQ0, hQd, hk⟩
  by_contra hq
  push Not at hq
  -- R coefficients vanish
  have hRc : ∀ R : K[X], R.degree < (m : WithBot ℕ) → ∀ j, m ≤ j → R.coeff j = 0 := by
    intro R hR j hj
    apply coeff_eq_zero_of_degree_lt
    exact lt_of_lt_of_le hR (by exact_mod_cast hj)
  set T := derivative^[q - 1] (Q * f) with hTdef
  obtain ⟨P, R, hTPR, hR⟩ : ∃ P R : K[X], T = P * f + R ∧ R.degree < (m : WithBot ℕ) := by
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (by omega : q ≠ 0)) with h | h
    · refine ⟨Q, 0, ?_, ?_⟩
      · rw [hTdef, ← h]; simp
      · simp
    · exact hk (q - 1) (by omega) (by omega)
  obtain ⟨P2, R2, hT2, hR2⟩ : ∃ P R : K[X], derivative T = P * f + R ∧
      R.degree < (m : WithBot ℕ) := by
    have := hk q (by omega) le_rfl
    rwa [show q = (q - 1) + 1 by omega, Function.iterate_succ_apply'] at this
  have hQf : (Q * f).natDegree = q + (k + 5) := by
    rw [natDegree_mul hQ0 hf0, hQd, hfdeg]
  have hTdeg : ∀ N, k + 6 < N → T.coeff N = 0 := by
    intro N hN
    apply coeff_eq_zero_of_natDegree_lt
    have := natDegree_iterate_derivative (Q * f) (q - 1)
    rw [← hTdef, hQf] at this
    omega
  have hTtop : T.coeff (k + 6) ≠ 0 := by
    rw [hTdef, coeff_iterate_derivative, nsmul_eq_mul]
    have he : k + 6 + (q - 1) = (Q * f).natDegree := by rw [hQf]; omega
    rw [he, coeff_natDegree]
    refine mul_ne_zero ?_ (leadingCoeff_ne_zero.mpr (mul_ne_zero hQ0 hf0))
    rw [Nat.cast_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hmk : m ≤ k + 2 := by omega
  have hlin : ∀ (β γ : K) (p : K[X]) (j : ℕ),
      ((C β * X + C γ) * p).coeff (j + 1) = β * p.coeff j + γ * p.coeff (j + 1) := by
    intro β γ p j
    simp [add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]
  have hPdeg : P.natDegree ≤ 1 := by
    by_cases hP : P = 0
    · simp [hP]
    have h1 := natDegree_mul hP hf0
    have h2 : (P * f).natDegree ≤ k + 6 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have := congrArg (coeff · N) hTPR
      simp only [coeff_add] at this
      rw [hTdeg N (by exact_mod_cast hN), hRc R hR N (by omega)] at this
      linear_combination -this
    omega
  have hPform := eq_X_add_C_of_natDegree_le_one hPdeg
  set β := P.coeff 1
  set γ := P.coeff 0
  have hβ : β ≠ 0 := by
    have := congrArg (coeff · (k + 6)) hTPR
    simp only [coeff_add] at this
    rw [hPform, hlin, hRc R hR _ (by omega), show k + 5 + 1 = k + 6 by omega,
      hflead, hfhi (k + 6) (by omega)] at this
    intro h0; apply hTtop; rw [this, h0]; ring
  have hder : derivative T = derivative P * f + P * derivative f + derivative R := by
    rw [hTPR, derivative_add, derivative_mul]
  have key0 : P * derivative f = (P2 - derivative P) * f + (R2 - derivative R) := by
    linear_combination hT2 - hder
  set Pc := P2 - derivative P
  set S := R2 - derivative R
  have hSc : ∀ j, m ≤ j → S.coeff j = 0 := by
    intro j hj
    simp only [S, coeff_sub, coeff_derivative, hRc R2 hR2 j hj, hRc R hR (j + 1) (by omega)]
    ring
  have hfd : ∀ j, k + 5 ≤ j → (derivative f).coeff j = 0 := by
    intro j hj; rw [coeff_derivative, hfhi (j + 1) (by omega), zero_mul]
  have hPc : Pc.natDegree = 0 := by
    by_cases hP : Pc = 0
    · simp [hP]
    have h1 := natDegree_mul hP hf0
    have h2 : (Pc * f).natDegree ≤ k + 5 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      have := congrArg (coeff · (N' + 1)) key0
      simp only [coeff_add] at this
      rw [hPform, hlin, hfd N' (by omega), hfd (N' + 1) (by omega),
        hSc _ (by omega)] at this
      linear_combination -this
    omega
  set c := Pc.coeff 0
  have hPcC : Pc = C c := eq_C_of_natDegree_eq_zero hPc
  rw [hPcC, hPform] at key0
  have hode : ∀ j, m ≤ j + 1 → β * (f.coeff (j + 1) * ((j : K) + 1)) +
      γ * (f.coeff (j + 1 + 1) * ((j : K) + 1 + 1)) = c * f.coeff (j + 1) := by
    intro j hj
    have := congrArg (coeff · (j + 1)) key0
    simp only [coeff_add, coeff_C_mul, hlin, coeff_derivative, hSc _ hj, add_zero] at this
    push_cast at this
    linear_combination this
  have hid := qdiff_aux g (k + 4)
  change C g * (X - C (g ^ (k + 4))) * f.comp (C g * X) =
    C (g ^ (k + 4 + 1)) * (C g * X - 1) * f at hid
  have hid2 : C g * (X * f.comp (C g * X)) - C (g * g ^ (k + 4)) * f.comp (C g * X) =
      C (g ^ (k + 5)) * (C g * (X * f)) - C (g ^ (k + 5)) * f := by
    rw [C_mul]; linear_combination hid
  have hqd : ∀ j, g * (f.coeff j * g ^ j) - g * g ^ (k + 4) * (f.coeff (j + 1) * g ^ (j + 1)) =
      g ^ (k + 5) * (g * f.coeff j) - g ^ (k + 5) * f.coeff (j + 1) := by
    intro j
    have := congrArg (coeff · (j + 1)) hid2
    simp only [coeff_sub, coeff_C_mul, coeff_X_mul, comp_C_mul_X_coeff] at this
    linear_combination this
  have o3 := hode (k + 4) (by omega)
  have o2 := hode (k + 3) (by omega)
  have o1 := hode (k + 2) (by omega)
  have o0 := hode (k + 1) (by omega)
  have q2 := hqd (k + 4)
  have q1 := hqd (k + 3)
  have q0 := hqd (k + 2)
  simp only [show k + 4 + 1 = k + 5 by omega, show k + 5 + 1 = k + 6 by omega,
    show k + 3 + 1 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega,
    show k + 1 + 1 = k + 2 by omega, hflead, hfhi (k + 6) (by omega)] at o3 o2 o1 o0 q2 q1 q0
  push_cast at o3 o2 o1 o0
  have hk5 : ((k : K) + 5) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (k + 4))
  have hk4 : ((k : K) + 5) - 1 ≠ 0 := by
    have : ((k : K) + 5) - 1 = ((k + 4 : ℕ) : K) := by push_cast; ring
    rw [this]; exact_mod_cast (Nat.succ_ne_zero (k + 3))
  have hk3 : ((k : K) + 5) - 2 ≠ 0 := by
    have : ((k : K) + 5) - 2 = ((k + 3 : ℕ) : K) := by push_cast; ring
    rw [this]; exact_mod_cast (Nat.succ_ne_zero (k + 2))
  have hk6 : ((k : K) + 5) + 1 ≠ 0 := by
    have : ((k : K) + 5) + 1 = ((k + 6 : ℕ) : K) := by push_cast; ring
    rw [this]; exact_mod_cast (Nat.succ_ne_zero (k + 5))
  have hg1 : g ≠ 1 := by simpa using horder 1 one_pos
  have hG : g ^ 3 * g ^ (k + 2) ≠ 1 := by
    rw [← pow_add]; exact horder _ (by omega)
  exact alg_aux β γ c g (g ^ (k + 2)) (f.coeff (k + 4)) (f.coeff (k + 3)) (f.coeff (k + 2))
    ((k : K) + 5) hβ hg hg1 hG (pow_ne_zero _ hg) hk4 hk5 hk6
    (by linear_combination o3) (by linear_combination o2) (by linear_combination o1)
    (by linear_combination o0) (by linear_combination q2) (by linear_combination q1)
    (by linear_combination q0)

