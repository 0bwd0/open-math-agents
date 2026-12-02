import OMAStatements.S_oeis_a275975

-- Problem: A275975: Decimal expansion of Sum_{k>=0}((-1)^k/2^(2^k)).
-- Upstream: formal-conjectures statements/oeis-a275975.lean:0 (declaration OMA.S_oeis_a275975.main)
-- Credit: @thechendev-tech (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A275975Proof

open scoped BigOperators
open PowerSeries Polynomial

/-! ### Part 1: Formal power series transcendence over `ℚ[X]` -/

open Classical in
/-- Formal power series `G(X) = ∑_{k ≥ 0} (-1)^k X^{2^k}` over `ℚ`. -/
noncomputable def G : PowerSeries ℚ :=
  PowerSeries.mk fun r =>
    if ∃ k : ℕ, r = 2 ^ k then (-1 : ℚ) ^ (Nat.log 2 r) else 0

open Classical in
lemma coeff_G (r : ℕ) :
    PowerSeries.coeff r G =
      if ∃ k : ℕ, r = 2 ^ k then (-1 : ℚ) ^ (Nat.log 2 r) else 0 := by
  simp [G]

lemma coeff_G_two_pow (k : ℕ) :
    PowerSeries.coeff (2 ^ k) G = (-1 : ℚ) ^ k := by
  rw [coeff_G, if_pos ⟨k, rfl⟩, Nat.log_pow (by norm_num)]

lemma coeff_G_eq_zero_of_not_two_pow {r : ℕ} (h : ¬ ∃ k : ℕ, r = 2 ^ k) :
    PowerSeries.coeff r G = 0 := by
  rw [coeff_G, if_neg h]

/-- Substitution `X ↦ X^2` on formal power series over `ℚ`. -/
noncomputable def substX2Fun (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun r => if r % 2 = 0 then PowerSeries.coeff (r / 2) f else 0

lemma coeff_substX2Fun (f : PowerSeries ℚ) (r : ℕ) :
    PowerSeries.coeff r (substX2Fun f) =
      if r % 2 = 0 then PowerSeries.coeff (r / 2) f else 0 := by
  simp [substX2Fun]

noncomputable def substX2 : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun := substX2Fun
  map_one' := by
    apply PowerSeries.ext
    intro r
    rw [coeff_substX2Fun, PowerSeries.coeff_one, PowerSeries.coeff_one]
    by_cases hr : r = 0
    · subst hr; simp
    · rw [if_neg hr]
      split_ifs with h1 h2
      · omega
      · rfl
      · rfl
  map_mul' f g := by
    apply PowerSeries.ext
    intro r
    rw [coeff_substX2Fun, PowerSeries.coeff_mul r]
    by_cases hr : r % 2 = 0
    · rw [if_pos hr, PowerSeries.coeff_mul (r / 2)]
      have hsub : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal r,
          PowerSeries.coeff p.1 (substX2Fun f) * PowerSeries.coeff p.2 (substX2Fun g) =
            if p.1 % 2 = 0 ∧ p.2 % 2 = 0 then
              PowerSeries.coeff (p.1 / 2) f * PowerSeries.coeff (p.2 / 2) g
            else 0 := by
        intro p _
        rw [coeff_substX2Fun, coeff_substX2Fun]
        by_cases h1 : p.1 % 2 = 0 <;> by_cases h2 : p.2 % 2 = 0 <;> simp [h1, h2]
      rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
      refine Finset.sum_nbij (fun p => (2 * p.1, 2 * p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (by omega) (by omega)
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter,
          Finset.HasAntidiagonal.mem_antidiagonal] at hq
        refine ⟨(q.1 / 2, q.2 / 2), ?_, ?_⟩
        · simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      · intro p _
        have h1 : 2 * p.1 / 2 = p.1 := by omega
        have h2 : 2 * p.2 / 2 = p.2 := by omega
        simp [h1, h2]
    · rw [if_neg hr]
      symm
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_substX2Fun, coeff_substX2Fun]
      have : p.1 % 2 ≠ 0 ∨ p.2 % 2 ≠ 0 := by omega
      rcases this with h1 | h2
      · simp [h1]
      · simp [h2]
  map_zero' := by
    apply PowerSeries.ext
    intro r
    simp [coeff_substX2Fun]
  map_add' f g := by
    apply PowerSeries.ext
    intro r
    simp only [coeff_substX2Fun, map_add]
    split_ifs <;> ring

lemma coeff_substX2 (f : PowerSeries ℚ) (r : ℕ) :
    PowerSeries.coeff r (substX2 f) =
      if r % 2 = 0 then PowerSeries.coeff (r / 2) f else 0 :=
  coeff_substX2Fun f r

/-- Substitution `X ↦ X^2` on polynomials over `ℚ`. -/
noncomputable def polySubstX2 : Polynomial ℚ →+* Polynomial ℚ :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)

lemma coeff_polySubstX2 (p : Polynomial ℚ) (r : ℕ) :
    (polySubstX2 p).coeff r = if r % 2 = 0 then p.coeff (r / 2) else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq]
    split_ifs <;> ring
  | monomial n a =>
    simp only [polySubstX2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      Polynomial.coeff_C_mul, ← pow_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases hr : r % 2 = 0
    · rw [if_pos hr]
      by_cases h : r = 2 * n
      · subst h; simp
      · have h' : n ≠ r / 2 := by omega
        simp [h, h']
    · rw [if_neg hr]
      have h : r ≠ 2 * n := by omega
      simp [h]

lemma substX2_coe (p : Polynomial ℚ) :
    substX2 (p : PowerSeries ℚ) = ((polySubstX2 p : Polynomial ℚ) : PowerSeries ℚ) := by
  ext r
  simp [coeff_substX2, coeff_polySubstX2]

lemma G_func_eq : G + substX2 G = PowerSeries.X := by
  apply PowerSeries.ext
  intro r
  rw [map_add, coeff_substX2]
  rcases r with _ | _ | r
  · rw [if_pos (by omega), Nat.zero_div, PowerSeries.coeff_zero_X]
    have hnot : ¬ ∃ k : ℕ, 0 = 2 ^ k := by
      rintro ⟨k, hk⟩
      exact absurd hk.symm (by positivity)
    rw [coeff_G_eq_zero_of_not_two_pow hnot, add_zero]
  · rw [if_neg (by omega), add_zero, PowerSeries.coeff_one_X]
    simpa using coeff_G_two_pow 0
  · have hX0 : PowerSeries.coeff (r + 2) (PowerSeries.X : PowerSeries ℚ) = 0 := by
      rw [PowerSeries.coeff_X, if_neg (by omega)]
    rw [hX0]
    by_cases heven : (r + 2) % 2 = 0
    · rw [if_pos heven]
      by_cases hpow : ∃ k : ℕ, (r + 2) / 2 = 2 ^ k
      · rcases hpow with ⟨k, hk⟩
        have hr_eq : r + 2 = 2 ^ (k + 1) := by
          rw [pow_succ]; omega
        rw [hk, hr_eq, coeff_G_two_pow, coeff_G_two_pow, pow_succ]
        ring
      · have hnot : ¬ ∃ k : ℕ, r + 2 = 2 ^ k := by
          rintro ⟨k, hk⟩
          rcases k with _ | k
          · omega
          · apply hpow
            refine ⟨k, ?_⟩
            rw [pow_succ] at hk
            omega
        rw [coeff_G_eq_zero_of_not_two_pow hnot, coeff_G_eq_zero_of_not_two_pow hpow, add_zero]
    · rw [if_neg heven, add_zero]
      have hnot : ¬ ∃ k : ℕ, r + 2 = 2 ^ k := by
        rintro ⟨k, hk⟩
        rcases k with _ | k
        · omega
        · rw [pow_succ] at hk
          omega
      exact coeff_G_eq_zero_of_not_two_pow hnot

lemma eq_G_of_func_eq (H : PowerSeries ℚ) (hH : H + substX2 H = PowerSeries.X) :
    H = G := by
  ext r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have h1 := congr_arg (PowerSeries.coeff r) hH
    have h2 := congr_arg (PowerSeries.coeff r) G_func_eq
    simp only [map_add, coeff_substX2] at h1 h2
    rcases r with _ | r
    · simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div] at h1 h2
      linarith
    · by_cases heven : (r + 1) % 2 = 0
      · rw [if_pos heven] at h1 h2
        have hlt : (r + 1) / 2 < r + 1 := by omega
        rw [ih _ hlt] at h1
        linarith
      · rw [if_neg heven] at h1 h2
        linarith

lemma G_not_rat (A B : Polynomial ℚ) (hA : A ≠ 0) :
    (A : PowerSeries ℚ) * G ≠ (B : PowerSeries ℚ) := by
  intro heq
  set d0 := A.natTrailingDegree
  have hAd0 : A.coeff d0 ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hA
  set k := max A.natDegree B.natDegree + 2
  have hk_pow : 2 ^ (k - 1) > A.natDegree := by
    have h1 : k - 1 = max A.natDegree B.natDegree + 1 := by omega
    rw [h1]
    have h2 : max A.natDegree B.natDegree + 1 < 2 ^ (max A.natDegree B.natDegree + 1) :=
      Nat.lt_two_pow_self
    omega
  have hk_powB : 2 ^ k > B.natDegree := by
    have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  set r := 2 ^ k + d0
  have hr := congr_arg (PowerSeries.coeff r) heq
  rw [PowerSeries.coeff_mul r, Polynomial.coeff_coe] at hr
  have hB0 : B.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hB0] at hr
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal r,
      PowerSeries.coeff p.1 (A : PowerSeries ℚ) * PowerSeries.coeff p.2 G =
      A.coeff d0 * (-1 : ℚ) ^ k := by
    rw [Finset.sum_eq_single (d0, 2 ^ k)]
    · rw [Polynomial.coeff_coe, coeff_G_two_pow]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [Polynomial.coeff_coe]
      by_cases hAi : A.coeff p.1 = 0
      · simp [hAi]
      · by_cases hGj : PowerSeries.coeff p.2 G = 0
        · simp [hGj]
        · exfalso
          have h1 : d0 ≤ p.1 := Polynomial.natTrailingDegree_le_of_ne_zero hAi
          have h2 : p.1 ≤ A.natDegree := Polynomial.le_natDegree_of_ne_zero hAi
          have h3 : ∃ l : ℕ, p.2 = 2 ^ l := by
            by_contra hnot
            exact hGj (coeff_G_eq_zero_of_not_two_pow hnot)
          rcases h3 with ⟨l, hl⟩
          have hl_le : l ≤ k := by
            by_contra hlt
            push_neg at hlt
            have : 2 ^ k < 2 ^ l := Nat.pow_lt_pow_right (by norm_num) hlt
            omega
          by_cases hlk : l = k
          · subst hlk
            apply hne
            exact Prod.ext (by omega) (by omega)
          · have hlt : l ≤ k - 1 := by omega
            have hpow_le : 2 ^ l ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) hlt
            have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
            omega
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  rw [hsum] at hr
  have hne0 : A.coeff d0 * (-1 : ℚ) ^ k ≠ 0 := mul_ne_zero hAd0 (pow_ne_zero k (by norm_num))
  exact hne0 hr

/-- Helper: reconstruct a polynomial from its coefficients up to `K`. -/
lemma eq_sum_range_of_coeff_eq_zero {R : Type*} [Semiring R] (p : Polynomial R) (K : ℕ)
    (h : ∀ r ≥ K, p.coeff r = 0) :
    p = ∑ r ∈ Finset.range K, Polynomial.C (p.coeff r) * Polynomial.X ^ r := by
  ext r
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r < K
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hne
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hr) hmem
  · rw [h r (not_lt.mp hr)]
    symm
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.mem_range] at hb
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show r ≠ b by omega]

/-- Evaluation of `P ∈ (ℚ[X])[Y]` at `f ∈ ℚ[[X]]`. -/
noncomputable def evalPS (P : Polynomial (Polynomial ℚ)) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  P.eval₂ Polynomial.coeToPowerSeries.ringHom f

lemma evalPS_substX2 (P : Polynomial (Polynomial ℚ)) :
    evalPS (P.eval₂ (Polynomial.C.comp polySubstX2) (Polynomial.C Polynomial.X - Polynomial.X)) G =
      substX2 (evalPS P G) := by
  induction P using Polynomial.induction_on' with
  | add P1 P2 h1 h2 =>
    simp only [evalPS, Polynomial.eval₂_add, map_add] at h1 h2 ⊢
    rw [h1, h2]
  | monomial k A =>
    simp only [evalPS, Polynomial.eval₂_monomial, RingHom.comp_apply,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X, map_mul, map_pow]
    rw [substX2_coe]
    have hXG : PowerSeries.X - G = substX2 G := (eq_sub_of_add_eq' G_func_eq).symm
    rw [hXG]

/-- Auxiliary powers `(X - Y)^k` in `(ℚ[X])[Y]`. -/
noncomputable def F_poly (k : ℕ) : Polynomial (Polynomial ℚ) :=
  (Polynomial.C Polynomial.X - Polynomial.X) ^ k

lemma coeff_F_poly_succ_zero (k : ℕ) :
    (F_poly (k + 1)).coeff 0 = (F_poly k).coeff 0 * Polynomial.X := by
  have h : F_poly (k + 1) = F_poly k * Polynomial.C Polynomial.X - F_poly k * Polynomial.X := by
    simp only [F_poly, pow_succ]; ring
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_zero, sub_zero]

lemma coeff_F_poly_succ_succ (k r : ℕ) :
    (F_poly (k + 1)).coeff (r + 1) =
      (F_poly k).coeff (r + 1) * Polynomial.X - (F_poly k).coeff r := by
  have h : F_poly (k + 1) = F_poly k * Polynomial.C Polynomial.X - F_poly k * Polynomial.X := by
    simp only [F_poly, pow_succ]; ring
  rw [h, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X]

lemma coeff_F_poly_gt (k r : ℕ) (h : k < r) : (F_poly k).coeff r = 0 := by
  induction k generalizing r with
  | zero =>
    simp only [F_poly, pow_zero, Polynomial.coeff_one]
    rw [if_neg (by omega)]
  | succ k ih =>
    rcases r with _ | r
    · omega
    · rw [coeff_F_poly_succ_succ, ih (r + 1) (by omega), ih r (by omega)]
      ring

lemma coeff_F_poly_self (k : ℕ) : (F_poly k).coeff k = (-1 : Polynomial ℚ) ^ k := by
  induction k with
  | zero => simp [F_poly]
  | succ k ih =>
    rw [coeff_F_poly_succ_succ, coeff_F_poly_gt k (k + 1) (by omega), ih, pow_succ]
    ring

lemma coeff_F_poly_pred (k : ℕ) :
    (F_poly (k + 1)).coeff k =
      ((k + 1 : ℕ) : Polynomial ℚ) * (-1 : Polynomial ℚ) ^ k * Polynomial.X := by
  induction k with
  | zero =>
    rw [coeff_F_poly_succ_zero]
    simp [F_poly]
  | succ k ih =>
    rw [coeff_F_poly_succ_succ, coeff_F_poly_self (k + 1), ih]
    push_cast
    rw [pow_succ]
    ring

/-- Factor out `X^t` from a polynomial whose coefficients below `t` vanish. -/
lemma poly_factor_X_pow (f : Polynomial ℚ) (t : ℕ) (h : ∀ i < t, f.coeff i = 0) :
    ∃ f0 : Polynomial ℚ, Polynomial.X ^ t * f0 = f ∧ f0.coeff 0 = f.coeff t := by
  let f0 : Polynomial ℚ :=
    ∑ i ∈ Finset.range (f.natDegree + 1), Polynomial.C (f.coeff (i + t)) * Polynomial.X ^ i
  refine ⟨f0, ?_, ?_⟩
  · ext r
    rw [mul_comm, Polynomial.coeff_mul_X_pow']
    by_cases hrt : t ≤ r
    · rw [if_pos hrt]
      simp only [f0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hlt : r - t < f.natDegree + 1
      · rw [Finset.sum_eq_single (r - t)]
        · simp [Nat.sub_add_cancel hrt]
        · intro b _ hne
          rw [if_neg (Ne.symm hne), mul_zero]
        · intro hmem
          exact absurd (Finset.mem_range.mpr hlt) hmem
      · have hzero : f.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero]
        apply Finset.sum_eq_zero
        intro b hb
        rw [Finset.mem_range] at hb
        rw [if_neg (by omega), mul_zero]
    · rw [if_neg hrt, h r (by omega)]
  · simp only [f0, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hne
      rw [if_neg (Ne.symm hne), mul_zero]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hmem

/-- `G` is transcendental over `ℚ[X]`: no nonzero `P ∈ (ℚ[X])[Y]` satisfies `P(X, G) = 0`. -/
theorem G_transcendental_poly :
    ∀ P : Polynomial (Polynomial ℚ), P ≠ 0 → evalPS P G ≠ 0 := by
  by_contra h
  push_neg at h
  have hex : ∃ m : ℕ, ∃ P : Polynomial (Polynomial ℚ),
      P ≠ 0 ∧ P.natDegree = m ∧ evalPS P G = 0 := by
    rcases h with ⟨P, hPne, hP0⟩
    exact ⟨P.natDegree, P, hPne, rfl, hP0⟩
  classical
  set m := Nat.find hex
  obtain ⟨P, hPne, hPdeg, hP0⟩ := Nat.find_spec hex
  have hm_min : ∀ P' : Polynomial (Polynomial ℚ),
      P' ≠ 0 → evalPS P' G = 0 → m ≤ P'.natDegree := by
    intro P' hP'ne hP'0
    exact Nat.find_min' hex ⟨P', hP'ne, rfl, hP'0⟩
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have hPeq : P = Polynomial.C (P.coeff 0) := by
      have h1 := eq_sum_range_of_coeff_eq_zero P 1 (fun r hr =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
      simpa using h1
    have h0 : (P.coeff 0 : PowerSeries ℚ) = 0 := by
      have h1 : evalPS (Polynomial.C (P.coeff 0)) G = 0 := by rwa [← hPeq]
      simpa [evalPS] using h1
    have hcoeff0 : P.coeff 0 = 0 := Polynomial.coe_eq_zero_iff.mp h0
    apply hPne
    rw [hPeq, hcoeff0, map_zero]
  obtain ⟨m', hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
  set Q : Polynomial (Polynomial ℚ) :=
    P.eval₂ (Polynomial.C.comp polySubstX2) (Polynomial.C Polynomial.X - Polynomial.X)
  have hQ0 : evalPS Q G = 0 := by
    rw [evalPS_substX2, hP0, map_zero]
  have hQ_sum : Q = ∑ k ∈ Finset.range (m' + 2),
      Polynomial.C (polySubstX2 (P.coeff k)) * F_poly k := by
    have hPsum : P = ∑ k ∈ Finset.range (m' + 2),
        Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
      eq_sum_range_of_coeff_eq_zero P (m' + 2) (fun r hr =>
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))
    conv_lhs => rw [show Q = P.eval₂ (Polynomial.C.comp polySubstX2)
        (Polynomial.C Polynomial.X - Polynomial.X) from rfl, hPsum]
    rw [Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [F_poly]
  have hQ_coeff : ∀ r : ℕ, Q.coeff r =
      ∑ k ∈ Finset.range (m' + 2), polySubstX2 (P.coeff k) * (F_poly k).coeff r := by
    intro r
    rw [hQ_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul]
  have hQ_gt : ∀ r > m' + 1, Q.coeff r = 0 := by
    intro r hr
    rw [hQ_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [coeff_F_poly_gt k r (by omega), mul_zero]
  have hQ_top : Q.coeff (m' + 1) =
      polySubstX2 (P.coeff (m' + 1)) * (-1 : Polynomial ℚ) ^ (m' + 1) := by
    rw [hQ_coeff, Finset.sum_range_succ]
    have hrest : ∑ k ∈ Finset.range (m' + 1),
        polySubstX2 (P.coeff k) * (F_poly k).coeff (m' + 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [coeff_F_poly_gt k (m' + 1) (by omega), mul_zero]
    rw [hrest, zero_add, coeff_F_poly_self]
  have hQ_sub : Q.coeff m' =
      (-1 : Polynomial ℚ) ^ m' *
        (polySubstX2 (P.coeff m') +
          ((m' + 1 : ℕ) : Polynomial ℚ) * Polynomial.X * polySubstX2 (P.coeff (m' + 1))) := by
    rw [hQ_coeff, Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest : ∑ k ∈ Finset.range m',
        polySubstX2 (P.coeff k) * (F_poly k).coeff m' = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      rw [coeff_F_poly_gt k m' (by omega), mul_zero]
    rw [hrest, zero_add, coeff_F_poly_self, coeff_F_poly_pred]
    ring
  set Am : Polynomial ℚ := P.coeff (m' + 1)
  set Am1 : Polynomial ℚ := P.coeff m'
  have hAm_ne : Am ≠ 0 := by
    have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hdeg : P.natDegree = m' + 1 := hPdeg.trans hm_eq
    rwa [hdeg] at hlc
  set R : Polynomial (Polynomial ℚ) :=
    Polynomial.C Am * Q - Polynomial.C ((-1 : Polynomial ℚ) ^ (m' + 1) * polySubstX2 Am) * P
  have hR0 : evalPS R G = 0 := by
    simp only [R, evalPS, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [show Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom G Q = evalPS Q G from rfl,
      show Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom G P = evalPS P G from rfl,
      hQ0, hP0]
    ring
  have hR_hi : ∀ r ≥ m' + 1, R.coeff r = 0 := by
    intro r hr
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hreq : r = m' + 1
    · subst hreq
      rw [hQ_top]
      ring
    · have hgt : r > m' + 1 := by omega
      rw [hQ_gt r hgt, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      ring
  have hR_eq0 : R = 0 := by
    by_contra hRne
    have hRdeg : R.natDegree ≤ m' :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun r hr => hR_hi r (by omega))
    have hmin := hm_min R hRne hR0
    omega
  have hR_coeff_m' : R.coeff m' = 0 := by rw [hR_eq0, Polynomial.coeff_zero]
  simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hR_coeff_m'
  rw [hQ_sub] at hR_coeff_m'
  have hsign1 : (-1 : Polynomial ℚ) ^ m' * (-1 : Polynomial ℚ) ^ m' = 1 := by
    rw [← mul_pow]; simp
  have hsign2 : (-1 : Polynomial ℚ) ^ m' * (-1 : Polynomial ℚ) ^ (m' + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, hsign1]; ring
  have hrel0 : Am * (polySubstX2 Am1 + ((m' + 1 : ℕ) : Polynomial ℚ) * Polynomial.X * polySubstX2 Am) +
      polySubstX2 Am * Am1 = 0 := by
    have hmul := congr_arg (fun z => (-1 : Polynomial ℚ) ^ m' * z) hR_coeff_m'
    rw [mul_zero] at hmul
    calc
      Am * (polySubstX2 Am1 + ((m' + 1 : ℕ) : Polynomial ℚ) * Polynomial.X * polySubstX2 Am) +
          polySubstX2 Am * Am1
        = ((-1 : Polynomial ℚ) ^ m' * (-1 : Polynomial ℚ) ^ m') *
            (Am * (polySubstX2 Am1 + ((m' + 1 : ℕ) : Polynomial ℚ) * Polynomial.X * polySubstX2 Am)) -
          ((-1 : Polynomial ℚ) ^ m' * (-1 : Polynomial ℚ) ^ (m' + 1)) * (polySubstX2 Am * Am1) := by
            rw [hsign1, hsign2]; ring
      _ = (-1 : Polynomial ℚ) ^ m' *
            (Am * ((-1 : Polynomial ℚ) ^ m' *
              (polySubstX2 Am1 + ((m' + 1 : ℕ) : Polynomial ℚ) * Polynomial.X * polySubstX2 Am)) -
            (-1 : Polynomial ℚ) ^ (m' + 1) * polySubstX2 Am * Am1) := by ring
      _ = 0 := hmul
  set U : Polynomial ℚ := -Am1
  set V : Polynomial ℚ := ((m' + 1 : ℕ) : Polynomial ℚ) * Am
  have hV_ne : V ≠ 0 := by
    apply mul_ne_zero _ hAm_ne
    rw [← Polynomial.C_eq_natCast, ne_eq, Polynomial.C_eq_zero]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m')
  have hUV : V * polySubstX2 U + polySubstX2 V * U = Polynomial.X * V * polySubstX2 V := by
    have hV2 : polySubstX2 V = ((m' + 1 : ℕ) : Polynomial ℚ) * polySubstX2 Am := by
      simp [V, map_mul, map_natCast]
    have hU2 : polySubstX2 U = -polySubstX2 Am1 := by simp [U, map_neg]
    rw [hV2, hU2]
    dsimp only [U, V]
    linear_combination -((m' + 1 : ℕ) : Polynomial ℚ) * hrel0
  set t := V.natTrailingDegree
  have hVt : V.coeff t ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hV_ne
  have hU_trail : ∀ i < t, U.coeff i = 0 := by
    by_contra hnot
    push_neg at hnot
    rcases hnot with ⟨i0, hi0_lt, hi0_ne⟩
    have hU_ne : U ≠ 0 := by
      intro hU0; rw [hU0, Polynomial.coeff_zero] at hi0_ne; exact hi0_ne rfl
    set s := U.natTrailingDegree
    have hs_lt : s < t := lt_of_le_of_lt (Polynomial.natTrailingDegree_le_of_ne_zero hi0_ne) hi0_lt
    have hUs : U.coeff s ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hU_ne
    have hEq := congr_arg (fun f : Polynomial ℚ => f.coeff (t + 2 * s)) hUV
    rw [Polynomial.coeff_add] at hEq
    have hterm1 : (V * polySubstX2 U).coeff (t + 2 * s) = V.coeff t * U.coeff s := by
      rw [Polynomial.coeff_mul]
      rw [Finset.sum_eq_single (t, 2 * s)]
      · rw [coeff_polySubstX2]; simp
      · intro p hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hne' : p.1 ≠ t ∨ p.2 ≠ 2 * s := by
          by_contra h
          exact hne (Prod.ext (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2))
        have hlt : p.1 < t ∨ p.2 < 2 * s := by omega
        rcases hlt with h1 | h2
        · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := V) h1, zero_mul]
        · rw [coeff_polySubstX2]
          split_ifs with hev
          · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := U) (by omega), mul_zero]
          · rw [mul_zero]
      · intro hmem
        exfalso
        apply hmem
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
    have hterm2 : (polySubstX2 V * U).coeff (t + 2 * s) = 0 := by
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hlt : p.1 < 2 * t ∨ p.2 < s := by omega
      rcases hlt with h1 | h2
      · rw [coeff_polySubstX2]
        split_ifs with hev
        · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega), zero_mul]
        · rw [zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h2, mul_zero]
    have hterm3 : (Polynomial.X * V * polySubstX2 V).coeff (t + 2 * s) = 0 := by
      rw [mul_assoc]
      rcases hts : t + 2 * s with _ | r'
      · rw [Polynomial.coeff_X_mul_zero]
      · rw [Polynomial.coeff_X_mul, Polynomial.coeff_mul]
        apply Finset.sum_eq_zero
        intro p hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hlt : p.1 < t ∨ p.2 < 2 * t := by omega
        rcases hlt with h1 | h2
        · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (p := V) h1, zero_mul]
        · rw [coeff_polySubstX2]
          split_ifs with hev
          · have h0 : V.coeff (p.2 / 2) = 0 :=
              Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)
            rw [h0, mul_zero]
          · rw [mul_zero]
    rw [hterm1, hterm2, hterm3, add_zero] at hEq
    exact mul_ne_zero hVt hUs hEq
  obtain ⟨U0, hU0_eq, _⟩ := poly_factor_X_pow U t hU_trail
  obtain ⟨V0, hV0_eq, hV0_0⟩ := poly_factor_X_pow V t (fun i hi =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi)
  have hV0_0_ne : V0.coeff 0 ≠ 0 := by rw [hV0_0]; exact hVt
  have hV0_ne : V0 ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hV0_0_ne; exact hV0_0_ne rfl
  have hpolyX2_X : polySubstX2 Polynomial.X = Polynomial.X ^ 2 := by
    simp [polySubstX2]
  have hU2_fac : polySubstX2 U = Polynomial.X ^ (2 * t) * polySubstX2 U0 := by
    rw [← hU0_eq, map_mul, map_pow, hpolyX2_X, ← pow_mul]
  have hV2_fac : polySubstX2 V = Polynomial.X ^ (2 * t) * polySubstX2 V0 := by
    rw [← hV0_eq, map_mul, map_pow, hpolyX2_X, ← pow_mul]
  have hUV0_mul : Polynomial.X ^ (3 * t) * (V0 * polySubstX2 U0 + polySubstX2 V0 * U0) =
      Polynomial.X ^ (3 * t) * (Polynomial.X * V0 * polySubstX2 V0) := by
    have hpow : Polynomial.X ^ t * Polynomial.X ^ (2 * t) =
        (Polynomial.X : Polynomial ℚ) ^ (3 * t) := by
      rw [← pow_add]; congr 1; omega
    calc
      Polynomial.X ^ (3 * t) * (V0 * polySubstX2 U0 + polySubstX2 V0 * U0)
        = (Polynomial.X ^ t * V0) * (Polynomial.X ^ (2 * t) * polySubstX2 U0) +
          (Polynomial.X ^ (2 * t) * polySubstX2 V0) * (Polynomial.X ^ t * U0) := by
            rw [← hpow]; ring
      _ = V * polySubstX2 U + polySubstX2 V * U := by
            rw [hV0_eq, hU0_eq, hU2_fac, hV2_fac]
      _ = Polynomial.X * V * polySubstX2 V := hUV
      _ = Polynomial.X * (Polynomial.X ^ t * V0) * (Polynomial.X ^ (2 * t) * polySubstX2 V0) := by
            rw [hV0_eq, hV2_fac]
      _ = Polynomial.X ^ (3 * t) * (Polynomial.X * V0 * polySubstX2 V0) := by
            rw [← hpow]; ring
  have hX3t_ne : (Polynomial.X : Polynomial ℚ) ^ (3 * t) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  have hUV0 : V0 * polySubstX2 U0 + polySubstX2 V0 * U0 = Polynomial.X * V0 * polySubstX2 V0 :=
    mul_left_cancel₀ hX3t_ne hUV0_mul
  have hUV0_ps : (V0 : PowerSeries ℚ) * substX2 (U0 : PowerSeries ℚ) +
      substX2 (V0 : PowerSeries ℚ) * (U0 : PowerSeries ℚ) =
      PowerSeries.X * (V0 : PowerSeries ℚ) * substX2 (V0 : PowerSeries ℚ) := by
    have h1 := congr_arg (fun p : Polynomial ℚ => (p : PowerSeries ℚ)) hUV0
    simpa [substX2_coe] using h1
  have hV0_unit : IsUnit (V0 : PowerSeries ℚ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe]
    exact IsUnit.mk0 _ hV0_0_ne
  obtain ⟨vu, hvu⟩ := hV0_unit
  set vinv : PowerSeries ℚ := ↑(vu⁻¹ : (PowerSeries ℚ)ˣ)
  have hV0_vinv : (V0 : PowerSeries ℚ) * vinv = 1 := by
    rw [← hvu]; exact Units.mul_inv vu
  have hV0_vinv2 : substX2 (V0 : PowerSeries ℚ) * substX2 vinv = 1 := by
    rw [← map_mul, hV0_vinv, map_one]
  set H : PowerSeries ℚ := (U0 : PowerSeries ℚ) * vinv
  have hH_func : H + substX2 H = PowerSeries.X := by
    have h1 : (H + substX2 H) * ((V0 : PowerSeries ℚ) * substX2 (V0 : PowerSeries ℚ)) =
        PowerSeries.X * ((V0 : PowerSeries ℚ) * substX2 (V0 : PowerSeries ℚ)) := by
      calc
        (H + substX2 H) * ((V0 : PowerSeries ℚ) * substX2 (V0 : PowerSeries ℚ))
          = (U0 : PowerSeries ℚ) * ((V0 : PowerSeries ℚ) * vinv) * substX2 (V0 : PowerSeries ℚ) +
            (V0 : PowerSeries ℚ) * substX2 (U0 : PowerSeries ℚ) *
              (substX2 (V0 : PowerSeries ℚ) * substX2 vinv) := by
              simp only [H, map_mul]; ring
        _ = (V0 : PowerSeries ℚ) * substX2 (U0 : PowerSeries ℚ) +
            substX2 (V0 : PowerSeries ℚ) * (U0 : PowerSeries ℚ) := by
              rw [hV0_vinv, hV0_vinv2]; ring
        _ = PowerSeries.X * (V0 : PowerSeries ℚ) * substX2 (V0 : PowerSeries ℚ) := hUV0_ps
        _ = PowerSeries.X * ((V0 : PowerSeries ℚ) * substX2 (V0 : PowerSeries ℚ)) := by ring
    have h2 := congr_arg (fun z => z * (vinv * substX2 vinv)) h1
    calc
      H + substX2 H
        = (H + substX2 H) * ((V0 : PowerSeries ℚ) * vinv) *
            (substX2 (V0 : PowerSeries ℚ) * substX2 vinv) := by
            rw [hV0_vinv, hV0_vinv2]; ring
      _ = (H + substX2 H) * ((V0 : PowerSeries ℚ) * substX2 (V0 : PowerSeries ℚ)) *
            (vinv * substX2 vinv) := by ring
      _ = PowerSeries.X * ((V0 : PowerSeries ℚ) * substX2 (V0 : PowerSeries ℚ)) *
            (vinv * substX2 vinv) := h2
      _ = PowerSeries.X * ((V0 : PowerSeries ℚ) * vinv) *
            (substX2 (V0 : PowerSeries ℚ) * substX2 vinv) := by ring
      _ = PowerSeries.X := by rw [hV0_vinv, hV0_vinv2]; ring
  have hHG : H = G := eq_G_of_func_eq H hH_func
  have hrat : (V0 : PowerSeries ℚ) * G = (U0 : PowerSeries ℚ) := by
    rw [← hHG]
    calc
      (V0 : PowerSeries ℚ) * ((U0 : PowerSeries ℚ) * vinv)
        = (U0 : PowerSeries ℚ) * ((V0 : PowerSeries ℚ) * vinv) := by ring
      _ = (U0 : PowerSeries ℚ) := by rw [hV0_vinv, mul_one]
  exact G_not_rat V0 U0 hV0_ne hrat

/-! ### Part 2: Elementary helpers for denominators, series, and polynomials -/

lemma rat_mul_den_dvd (q : ℚ) (D : ℕ) (hd : q.den ∣ D) :
    ((q.num * ((D / q.den : ℕ) : ℤ) : ℤ) : ℚ) = (D : ℚ) * q := by
  have hmul : (q.den : ℚ) * q = (q.num : ℚ) := by
    rw [mul_comm]
    exact Rat.mul_den_eq_num q
  have hD : (D : ℚ) = ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hd).symm
  rw [Int.cast_mul, Int.cast_natCast, hD, mul_assoc, hmul, mul_comm]

/-- A linear map from a higher-dimensional finite `ℚ`-vector space has a nonzero kernel element. -/
lemma exists_ne_zero_ker_of_card_lt {ι κ : Type} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card κ < Fintype.card ι) (L : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) :
    ∃ x : ι → ℚ, x ≠ 0 ∧ L x = 0 := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hxne
    exact h x hxne hx
  have hli : LinearIndependent ℚ (fun i => L (Pi.basisFun ℚ ι i)) :=
    (Pi.basisFun ℚ ι).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hinj)
  have hle := linearIndependent_le_basis (Pi.basisFun ℚ κ) _ hli
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Nat.cast_le] at hle
  omega

/-- Analytic function `g(z) = ∑_{k ≥ 0} (-1)^k z^{2^k}`. -/
noncomputable def g (z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * z ^ (2 ^ k)

lemma g_one_half : g (1 / 2 : ℝ) = OMA.S_oeis_a275975.c := by
  unfold g OMA.S_oeis_a275975.c
  congr 1
  ext k
  rw [one_div_pow, mul_one_div]

lemma summable_g_term {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Summable fun k : ℕ => (-1 : ℝ) ^ k * z ^ (2 ^ k) := by
  refine Summable.of_norm_bounded summable_geometric_two fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg hz0 _)]
  have h1 : z ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ (2 ^ k) := pow_le_pow_left₀ hz0 hz1 _
  have h2 : (1 / 2 : ℝ) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self.le)
  exact h1.trans h2

lemma g_func_pow {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) (n : ℕ) :
    g (z ^ (2 ^ n)) =
      (-1 : ℝ) ^ n * (g z - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * z ^ (2 ^ k)) := by
  have hs := summable_g_term hz0 hz1
  have hsplit := hs.sum_add_tsum_nat_add n
  have htail : (∑' k : ℕ, (-1 : ℝ) ^ (k + n) * z ^ (2 ^ (k + n))) =
      (-1 : ℝ) ^ n * g (z ^ (2 ^ n)) := by
    unfold g
    rw [← tsum_mul_left]
    congr 1
    ext k
    rw [pow_add, pow_add, mul_comm (2 ^ k) (2 ^ n), pow_mul]
    ring
  have hsub : (-1 : ℝ) ^ n * g (z ^ (2 ^ n)) =
      g z - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * z ^ (2 ^ k) := by
    unfold g at *
    linarith [hsplit, htail]
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc
    g (z ^ (2 ^ n))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * g (z ^ (2 ^ n)) := by rw [hsign, one_mul]
    _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * g (z ^ (2 ^ n))) := by ring
    _ = (-1 : ℝ) ^ n * (g z - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * z ^ (2 ^ k)) := by
          rw [hsub]

lemma abs_g_le_two {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) : |g z| ≤ 2 := by
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hasSum_geometric_two fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg hz0 _)]
  have h1 : z ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ (2 ^ k) := pow_le_pow_left₀ hz0 hz1 _
  have h2 : (1 / 2 : ℝ) ^ (2 ^ k) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.lt_two_pow_self.le)
  exact h1.trans h2

lemma abs_pow_sub_pow_le {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) (j : ℕ) :
    |a ^ j - b ^ j| ≤ (j : ℝ) * (2 : ℝ) ^ j * |a - b| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : a ^ (j + 1) - b ^ (j + 1) = a * (a ^ j - b ^ j) + (a - b) * b ^ j := by ring
    rw [hsplit]
    calc
      |a * (a ^ j - b ^ j) + (a - b) * b ^ j|
        ≤ |a * (a ^ j - b ^ j)| + |(a - b) * b ^ j| := abs_add_le _ _
      _ = |a| * |a ^ j - b ^ j| + |a - b| * |b| ^ j := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ 2 * ((j : ℝ) * (2 : ℝ) ^ j * |a - b|) + |a - b| * (2 : ℝ) ^ j := by
            have h1 : |a| * |a ^ j - b ^ j| ≤ 2 * ((j : ℝ) * (2 : ℝ) ^ j * |a - b|) :=
              mul_le_mul ha ih (abs_nonneg _) (by norm_num)
            have h2 : |a - b| * |b| ^ j ≤ |a - b| * (2 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb j) (abs_nonneg _)
            linarith
      _ ≤ ((j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 1) * |a - b| := by
            push_cast
            rw [pow_succ]
            have hnn : 0 ≤ (2 : ℝ) ^ j * |a - b| := by positivity
            nlinarith

/-- Two power series agreeing up to degree `ω` have agreeing products up to degree `ω`. -/
lemma coeff_mul_eq_of_coeff_eq_le {f1 f2 g1 g2 : PowerSeries ℚ} {ω : ℕ}
    (hf : ∀ r ≤ ω, PowerSeries.coeff r f1 = PowerSeries.coeff r f2)
    (hg : ∀ r ≤ ω, PowerSeries.coeff r g1 = PowerSeries.coeff r g2) :
    ∀ r ≤ ω, PowerSeries.coeff r (f1 * g1) = PowerSeries.coeff r (f2 * g2) := by
  intro r hr
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = r := by simpa using hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

lemma coeff_pow_eq_of_coeff_eq_le {f1 f2 : PowerSeries ℚ} {ω : ℕ}
    (hf : ∀ r ≤ ω, PowerSeries.coeff r f1 = PowerSeries.coeff r f2) (j : ℕ) :
    ∀ r ≤ ω, PowerSeries.coeff r (f1 ^ j) = PowerSeries.coeff r (f2 ^ j) := by
  induction j with
  | zero => intro r _; rfl
  | succ j ih =>
    intro r hr
    rw [pow_succ, pow_succ]
    exact coeff_mul_eq_of_coeff_eq_le ih hf r hr

/-- Coefficient degree bound for `(a*X - b)^j` over `ℤ`. -/
lemma coeff_linear_pow_eq_zero (a b : ℤ) (j : ℕ) :
    ∀ r > j, ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j).coeff r = 0 := by
  induction j with
  | zero =>
    intro r hr
    simp only [pow_zero, Polynomial.coeff_one]
    rw [if_neg (by omega)]
  | succ j ih =>
    intro r hr
    have hsplit : (Polynomial.C a * Polynomial.X - Polynomial.C b) ^ (j + 1) =
        (Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j * Polynomial.C a * Polynomial.X -
        (Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j * Polynomial.C b := by
      rw [pow_succ]; ring
    rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    rcases r with _ | r
    · omega
    · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
        ih r (by omega), ih (r + 1) (by omega)]
      ring

/-- Coefficient magnitude bound for `(a*X - b)^j` over `ℤ`. -/
lemma abs_coeff_linear_pow_le (a b : ℤ) (B : ℝ) (hB : 0 ≤ B)
    (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ 2 * B) (j : ℕ) :
    ∀ r : ℕ, |((((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j).coeff r : ℤ) : ℝ)| ≤
      (3 : ℝ) ^ j * B ^ j := by
  induction j with
  | zero =>
    intro r
    simp only [pow_zero, Polynomial.coeff_one, mul_one]
    split_ifs <;> norm_num
  | succ j ih =>
    intro r
    have hsplit : (Polynomial.C a * Polynomial.X - Polynomial.C b) ^ (j + 1) =
        (Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j * Polynomial.C a * Polynomial.X -
        (Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j * Polynomial.C b := by
      rw [pow_succ]; ring
    rw [hsplit, Polynomial.coeff_sub, Polynomial.coeff_mul_C]
    rcases r with _ | r
    · rw [Polynomial.coeff_mul_X_zero, zero_sub, Int.cast_neg, Int.cast_mul, abs_neg, abs_mul]
      have h1 := mul_le_mul (ih 0) hb (abs_nonneg _) (by positivity)
      have hnn : 0 ≤ (3 : ℝ) ^ j * B ^ j * B := by positivity
      rw [pow_succ, pow_succ]
      nlinarith
    · rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, Int.cast_sub, Int.cast_mul, Int.cast_mul]
      have htri := abs_sub
        ((((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j).coeff r : ℤ) * (a : ℝ))
        ((((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ j).coeff (r + 1) : ℤ) * (b : ℝ))
      rw [abs_mul, abs_mul] at htri
      have h1 := mul_le_mul (ih r) ha (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (ih (r + 1)) hb (abs_nonneg _) (by positivity)
      rw [pow_succ, pow_succ]
      nlinarith

/-! ### Part 3: Modular auxiliary lemmas for the Sylvester bound and `Pn` -/

private lemma pn_step_construct
    {m : ℕ} (p : Fin (m + 1) × Fin (m + 1) → ℤ)
    {C2 : ℝ} (hC2 : (∑ ij : Fin (m + 1) × Fin (m + 1), |(p ij : ℝ)|) * (3 : ℝ) ^ m ≤ C2)
    {n : ℕ} (hn1 : 1 ≤ n) :
    let q : ℕ := 2 ^ (n - 1)
    let zn : ℝ := (1 / 2 : ℝ) ^ (2 ^ n)
    let E_eval : ℝ → ℝ → ℝ := fun x y =>
      ∑ ij : Fin (m + 1) × Fin (m + 1), (p ij : ℝ) * x ^ (ij.1 : ℕ) * y ^ (ij.2 : ℕ)
    ∃ Pn : Polynomial ℤ,
      Polynomial.aeval OMA.S_oeis_a275975.c Pn = (2 : ℝ) ^ (3 * m * q) * E_eval zn (g zn) ∧
      (∀ r > m, Pn.coeff r = 0) ∧
      (∀ r : ℕ, |(Pn.coeff r : ℝ)| ≤ C2 * (2 : ℝ) ^ (3 * m * q)) := by
  dsimp only
  set c : ℝ := OMA.S_oeis_a275975.c
  set q : ℕ := 2 ^ (n - 1)
  have h2n_eq : 2 ^ n = 2 * q := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  set zn : ℝ := (1 / 2 : ℝ) ^ (2 ^ n)
  let E_eval : ℝ → ℝ → ℝ := fun x y =>
    ∑ ij : Fin (m + 1) × Fin (m + 1), (p ij : ℝ) * x ^ (ij.1 : ℕ) * y ^ (ij.2 : ℕ)
  set s_int : ℤ := ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (2 : ℤ) ^ (q - 2 ^ k)
  set S_n : ℝ := ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 ^ k)
  have hs_eq : (s_int : ℝ) = (2 : ℝ) ^ q * S_n := by
    simp only [s_int, S_n, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hkle : 2 ^ k ≤ q := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow : (2 : ℝ) ^ q * (1 / 2 : ℝ) ^ (2 ^ k) = (2 : ℝ) ^ (q - 2 ^ k) := by
      rw [one_div_pow, mul_one_div, div_eq_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)),
        ← pow_add, Nat.sub_add_cancel hkle]
    rw [← hpow]
    ring
  have hs_abs : |(s_int : ℝ)| ≤ 2 * (2 : ℝ) ^ q := by
    rw [hs_eq, abs_mul, abs_of_nonneg (by positivity)]
    have hSn_le : |S_n| ≤ 2 := by
      calc
        |S_n| ≤ ∑ k ∈ Finset.range n, |(-1 : ℝ) ^ k * (1 / 2 : ℝ) ^ (2 ^ k)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (by positivity)]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le
        _ ≤ 2 := sum_geometric_two_le n
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) q]
  have hg_zn : g zn = (-1 : ℝ) ^ n * (c - S_n) := by
    have h1 := g_func_pow (z := (1 / 2 : ℝ)) (by norm_num) le_rfl n
    rw [g_one_half] at h1
    exact h1
  set Pn : Polynomial ℤ :=
    ∑ ij : Fin (m + 1) × Fin (m + 1),
      Polynomial.C (p ij * (2 : ℤ) ^ (2 * q * (m - ij.1) + q * (m - ij.2)) *
          ((-1 : ℤ) ^ n) ^ (ij.2 : ℕ)) *
        (Polynomial.C ((2 : ℤ) ^ q) * Polynomial.X - Polynomial.C s_int) ^ (ij.2 : ℕ)
  refine ⟨Pn, ?_, ?_, ?_⟩
  · simp only [Pn, E_eval, map_sum, map_mul, map_pow, map_sub, Polynomial.aeval_C,
      Polynomial.aeval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    have hbase : (2 : ℝ) ^ q * c - (s_int : ℝ) = (2 : ℝ) ^ q * (c - S_n) := by
      rw [hs_eq]; ring
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat]
    rw [hbase, mul_pow, hg_zn, mul_pow]
    have h1 : zn ^ (ij.1 : ℕ) = 1 / (2 : ℝ) ^ (2 * q * (ij.1 : ℕ)) := by
      simp only [zn, h2n_eq, one_div_pow, ← pow_mul]
    rw [h1]
    have hi_le : (ij.1 : ℕ) ≤ m := Nat.lt_succ_iff.mp ij.1.2
    have hj_le : (ij.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp ij.2.2
    have hexp : 2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ)) + q * (ij.2 : ℕ) +
        2 * q * (ij.1 : ℕ) = 3 * m * q := by
      have hmi : 2 * q * (m - (ij.1 : ℕ)) + 2 * q * (ij.1 : ℕ) = 2 * q * m := by
        rw [← mul_add, Nat.sub_add_cancel hi_le]
      have hmj : q * (m - (ij.2 : ℕ)) + q * (ij.2 : ℕ) = q * m := by
        rw [← mul_add, Nat.sub_add_cancel hj_le]
      have h3 : 2 * q * m + q * m = 3 * m * q := by ring
      omega
    have hpow_eq : (2 : ℝ) ^ (2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ))) *
        ((2 : ℝ) ^ q) ^ (ij.2 : ℕ) =
        (2 : ℝ) ^ (3 * m * q) * (1 / (2 : ℝ) ^ (2 * q * (ij.1 : ℕ))) := by
      rw [← pow_mul, ← pow_add, mul_one_div,
        eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), ← pow_add, hexp]
    calc
      (p ij : ℝ) * (2 : ℝ) ^ (2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ))) *
          ((-1 : ℝ) ^ n) ^ (ij.2 : ℕ) * (((2 : ℝ) ^ q) ^ (ij.2 : ℕ) * (c - S_n) ^ (ij.2 : ℕ))
        = (p ij : ℝ) *
            ((2 : ℝ) ^ (2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ))) *
              ((2 : ℝ) ^ q) ^ (ij.2 : ℕ)) *
            (((-1 : ℝ) ^ n) ^ (ij.2 : ℕ) * (c - S_n) ^ (ij.2 : ℕ)) := by ring
      _ = (p ij : ℝ) * ((2 : ℝ) ^ (3 * m * q) * (1 / (2 : ℝ) ^ (2 * q * (ij.1 : ℕ)))) *
            (((-1 : ℝ) ^ n) ^ (ij.2 : ℕ) * (c - S_n) ^ (ij.2 : ℕ)) := by rw [hpow_eq]
      _ = (2 : ℝ) ^ (3 * m * q) * ((p ij : ℝ) * (1 / (2 : ℝ) ^ (2 * q * (ij.1 : ℕ))) *
            (((-1 : ℝ) ^ n) ^ (ij.2 : ℕ) * (c - S_n) ^ (ij.2 : ℕ))) := by ring
  · intro r hr
    simp only [Pn, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    apply Finset.sum_eq_zero
    intro ij _
    have hj_le : (ij.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp ij.2.2
    rw [coeff_linear_pow_eq_zero _ _ _ r (by omega), mul_zero]
  · intro r
    let term : Fin (m + 1) × Fin (m + 1) → ℝ := fun ij =>
      (p ij : ℝ) * (2 : ℝ) ^ (2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ))) *
        ((-1 : ℝ) ^ n) ^ (ij.2 : ℕ) *
        ((((Polynomial.C ((2 : ℤ) ^ q) * Polynomial.X - Polynomial.C s_int) ^
            (ij.2 : ℕ)).coeff r : ℤ) : ℝ)
    have hsum_eq : (Pn.coeff r : ℝ) = ∑ ij : Fin (m + 1) × Fin (m + 1), term ij := by
      simp only [Pn, term, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Int.cast_sum,
        Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
    rw [hsum_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ ij : Fin (m + 1) × Fin (m + 1), |term ij|
        ≤ ∑ ij : Fin (m + 1) × Fin (m + 1),
            |(p ij : ℝ)| * (3 : ℝ) ^ m * (2 : ℝ) ^ (3 * m * q) := by
          refine Finset.sum_le_sum fun ij _ => ?_
          dsimp only [term]
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _),
            abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, mul_one]
          have hlin := abs_coeff_linear_pow_le ((2 : ℤ) ^ q) s_int ((2 : ℝ) ^ q) (by positivity)
            (by push_cast; rw [abs_of_nonneg (by positivity)]) hs_abs (ij.2 : ℕ) r
          have hj_le : (ij.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp ij.2.2
          have h3le : (3 : ℝ) ^ (ij.2 : ℕ) ≤ (3 : ℝ) ^ m :=
            pow_le_pow_right₀ (by norm_num) hj_le
          have hexp_le : 2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ)) + q * (ij.2 : ℕ) ≤
              3 * m * q := by
            have hmj : q * (m - (ij.2 : ℕ)) + q * (ij.2 : ℕ) = q * m := by
              rw [← mul_add, Nat.sub_add_cancel hj_le]
            have hmi : 2 * q * (m - (ij.1 : ℕ)) ≤ 2 * q * m :=
              Nat.mul_le_mul_left _ (Nat.sub_le m _)
            have h3 : 2 * q * m + q * m = 3 * m * q := by ring
            omega
          have h2le : (2 : ℝ) ^ (2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ))) *
              ((2 : ℝ) ^ q) ^ (ij.2 : ℕ) ≤ (2 : ℝ) ^ (3 * m * q) := by
            rw [← pow_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) hexp_le
          calc
            |(p ij : ℝ)| * (2 : ℝ) ^ (2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ))) *
                |((((Polynomial.C ((2 : ℤ) ^ q) * Polynomial.X - Polynomial.C s_int) ^
                    (ij.2 : ℕ)).coeff r : ℤ) : ℝ)|
              ≤ |(p ij : ℝ)| * (2 : ℝ) ^ (2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ))) *
                  ((3 : ℝ) ^ (ij.2 : ℕ) * ((2 : ℝ) ^ q) ^ (ij.2 : ℕ)) :=
                mul_le_mul_of_nonneg_left hlin (by positivity)
            _ = |(p ij : ℝ)| * (3 : ℝ) ^ (ij.2 : ℕ) *
                  ((2 : ℝ) ^ (2 * q * (m - (ij.1 : ℕ)) + q * (m - (ij.2 : ℕ))) *
                    ((2 : ℝ) ^ q) ^ (ij.2 : ℕ)) := by ring
            _ ≤ |(p ij : ℝ)| * (3 : ℝ) ^ m * (2 : ℝ) ^ (3 * m * q) := by
                have h1 : |(p ij : ℝ)| * (3 : ℝ) ^ (ij.2 : ℕ) ≤ |(p ij : ℝ)| * (3 : ℝ) ^ m :=
                  mul_le_mul_of_nonneg_left h3le (abs_nonneg _)
                exact mul_le_mul h1 h2le (by positivity) (by positivity)
      _ = ((∑ ij : Fin (m + 1) × Fin (m + 1), |(p ij : ℝ)|) * (3 : ℝ) ^ m) *
            (2 : ℝ) ^ (3 * m * q) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ C2 * (2 : ℝ) ^ (3 * m * q) :=
          mul_le_mul_of_nonneg_right hC2 (by positivity)

private def sylvesterMatrix (m d : ℕ) (M Pn : Polynomial ℤ) :
    Matrix (Fin (m + d)) (Fin (m + d)) ℤ :=
  Matrix.of fun i j =>
    if (i : ℕ) < m then
      if (i : ℕ) ≤ (j : ℕ) then M.coeff ((j : ℕ) - (i : ℕ)) else 0
    else
      if (i : ℕ) - m ≤ (j : ℕ) then Pn.coeff ((j : ℕ) - ((i : ℕ) - m)) else 0

private lemma sylvesterMatrix_det_ne_zero
    {c : ℝ} {μ : Polynomial ℚ} (hμ_ne : μ ≠ 0)
    (hμ_dvd : ∀ B : Polynomial ℚ, Polynomial.aeval c B = 0 → μ ∣ B)
    {d : ℕ} (hd_eq : d = μ.natDegree)
    {M : Polynomial ℤ} {D_μ : ℕ} (hDμ_ne : (D_μ : ℚ) ≠ 0)
    (hM_map : M.map (algebraMap ℤ ℚ) = Polynomial.C (D_μ : ℚ) * μ)
    (hM_aeval : Polynomial.aeval c M = 0)
    (hM_coeff_hi : ∀ r > d, M.coeff r = 0)
    {m : ℕ} {Pn : Polynomial ℤ}
    (hPn_aeval_ne : Polynomial.aeval c Pn ≠ 0)
    (hPn_coeff_hi : ∀ r > m, Pn.coeff r = 0) :
    (sylvesterMatrix m d M Pn).det ≠ 0 := by
  intro hdet0
  let Sylv := sylvesterMatrix m d M Pn
  let SylvQ : Matrix (Fin (m + d)) (Fin (m + d)) ℚ := Sylv.map (Int.castRingHom ℚ)
  have hdetQ : SylvQ.det = 0 := by
    have := (Int.castRingHom ℚ).map_det Sylv
    simpa [SylvQ, Sylv, hdet0] using this.symm
  have hnot_unit : ¬ IsUnit SylvQ := by
    rw [Matrix.isUnit_iff_isUnit_det, hdetQ]
    exact not_isUnit_zero
  have hnot_inj : ¬ Function.Injective SylvQ.vecMul := by
    rwa [Matrix.vecMul_injective_iff_isUnit]
  rw [Function.Injective] at hnot_inj
  push_neg at hnot_inj
  obtain ⟨u, v, huv_eq, huv_ne⟩ := hnot_inj
  set w : Fin (m + d) → ℚ := u - v
  have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv_ne
  have hw_mul : Matrix.vecMul w SylvQ = 0 := by
    rw [Matrix.sub_vecMul, huv_eq, sub_self]
  set A : Polynomial ℚ :=
    ∑ k : Fin m, Polynomial.C (w (Fin.castAdd d k)) * Polynomial.X ^ (k : ℕ)
  set B : Polynomial ℚ :=
    ∑ l : Fin d, Polynomial.C (w (Fin.natAdd m l)) * Polynomial.X ^ (l : ℕ)
  set MQ : Polynomial ℚ := M.map (algebraMap ℤ ℚ)
  set PnQ : Polynomial ℚ := Pn.map (algebraMap ℤ ℚ)
  have hAB_eq0 : A * MQ + B * PnQ = 0 := by
    ext r
    rw [Polynomial.coeff_add, Polynomial.coeff_zero]
    have hA_coeff : (A * MQ).coeff r =
        ∑ k : Fin m, w (Fin.castAdd d k) *
          if (k : ℕ) ≤ r then (M.coeff (r - (k : ℕ)) : ℚ) else 0 := by
      simp only [A, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
        Polynomial.coeff_C_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm (Polynomial.X ^ (k : ℕ)) MQ, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp [MQ]
    have hB_coeff : (B * PnQ).coeff r =
        ∑ l : Fin d, w (Fin.natAdd m l) *
          if (l : ℕ) ≤ r then (Pn.coeff (r - (l : ℕ)) : ℚ) else 0 := by
      simp only [B, Finset.sum_mul, Polynomial.finsetSum_coeff, mul_assoc,
        Polynomial.coeff_C_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm (Polynomial.X ^ (l : ℕ)) PnQ, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp [PnQ]
    rw [hA_coeff, hB_coeff]
    by_cases hr : r < m + d
    · have hrow := congr_fun hw_mul ⟨r, hr⟩
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hrow
      rw [Fin.sum_univ_add] at hrow
      refine (congrArg₂ (· + ·) ?_ ?_).trans hrow
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [SylvQ, Sylv, sylvesterMatrix, Matrix.map_apply, Matrix.of_apply,
          Fin.val_castAdd, k.2, ↓reduceIte]
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun l _ => ?_
        have hnotlt : ¬ (m + (l : ℕ) < m) := by omega
        have hsub : m + (l : ℕ) - m = (l : ℕ) := by omega
        simp only [SylvQ, Sylv, sylvesterMatrix, Matrix.map_apply, Matrix.of_apply,
          Fin.val_natAdd, hnotlt, ↓reduceIte, hsub]
        split_ifs <;> simp
    · have h1 : ∑ k : Fin m, w (Fin.castAdd d k) *
          (if (k : ℕ) ≤ r then (M.coeff (r - (k : ℕ)) : ℚ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        split_ifs with hk
        · rw [hM_coeff_hi (r - (k : ℕ)) (by omega), Int.cast_zero, mul_zero]
        · rw [mul_zero]
      have h2 : ∑ l : Fin d, w (Fin.natAdd m l) *
          (if (l : ℕ) ≤ r then (Pn.coeff (r - (l : ℕ)) : ℚ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        split_ifs with hl
        · rw [hPn_coeff_hi (r - (l : ℕ)) (by omega), Int.cast_zero, mul_zero]
        · rw [mul_zero]
      rw [h1, h2, add_zero]
  have hB_aeval0 : Polynomial.aeval c B = 0 := by
    have h1 := congr_arg (Polynomial.aeval c) hAB_eq0
    simp only [map_add, map_mul, map_zero, MQ, PnQ, Polynomial.aeval_map_algebraMap,
      hM_aeval, mul_zero, zero_add] at h1
    exact (mul_eq_zero.mp h1).resolve_right hPn_aeval_ne
  have hB_eq0 : B = 0 := by
    by_contra hBne
    have hdvd : μ ∣ B := hμ_dvd B hB_aeval0
    have hdeg_le : d ≤ B.natDegree := by
      rw [hd_eq]; exact Polynomial.natDegree_le_of_dvd hdvd hBne
    have hB_hi : ∀ r ≥ d, B.coeff r = 0 := by
      intro r hr
      simp only [B, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg (by omega), mul_zero]
    have hdeg_lt : B.natDegree < d := by
      by_contra hge
      push_neg at hge
      have hlc : B.coeff B.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBne
      exact hlc (hB_hi B.natDegree hge)
    omega
  have hA_eq0 : A = 0 := by
    rw [hB_eq0, zero_mul, add_zero] at hAB_eq0
    have hMQ_ne : MQ ≠ 0 := by
      rw [show MQ = Polynomial.C (D_μ : ℚ) * μ from hM_map]
      exact mul_ne_zero (Polynomial.C_ne_zero.mpr hDμ_ne) hμ_ne
    exact (mul_eq_zero.mp hAB_eq0).resolve_right hMQ_ne
  apply hw_ne
  ext idx
  by_cases hlt : (idx : ℕ) < m
  · set k : Fin m := ⟨idx, hlt⟩
    have hidx : idx = Fin.castAdd d k := Fin.ext rfl
    rw [hidx, Pi.zero_apply]
    have h1 : A.coeff (k : ℕ) = 0 := by rw [hA_eq0, Polynomial.coeff_zero]
    simp only [A, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at h1
    rw [Finset.sum_eq_single k] at h1
    · simpa using h1
    · intro k' _ hne
      rw [if_neg (fun heq => hne (Fin.ext heq.symm)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  · set l : Fin d := ⟨(idx : ℕ) - m, by omega⟩
    have hidx : idx = Fin.natAdd m l := Fin.ext (by simp [l]; omega)
    rw [hidx, Pi.zero_apply]
    have h1 : B.coeff (l : ℕ) = 0 := by rw [hB_eq0, Polynomial.coeff_zero]
    simp only [B, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at h1
    rw [Finset.sum_eq_single l] at h1
    · simpa using h1
    · intro l' _ hne
      rw [if_neg (fun heq => hne (Fin.ext heq.symm)), mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem

private lemma sylvesterMatrix_lower_bound
    {c : ℝ} {d m : ℕ} (hd_pos : 0 < d)
    {M Pn : Polynomial ℤ}
    (hM_aeval : Polynomial.aeval c M = 0)
    (hM_coeff_hi : ∀ r > d, M.coeff r = 0)
    (hPn_coeff_hi : ∀ r > m, Pn.coeff r = 0)
    (hdet_ne : (sylvesterMatrix m d M Pn).det ≠ 0)
    {C_M B_P : ℝ} (hCM_ge1 : 1 ≤ C_M) (hBP_nn : 0 ≤ B_P)
    (hM_coeff_le : ∀ r : ℕ, |(M.coeff r : ℝ)| ≤ C_M)
    (hPn_coeff_le : ∀ r : ℕ, |(Pn.coeff r : ℝ)| ≤ B_P) :
    (1 : ℝ) ≤ (∑ l : Fin d, |c| ^ (l : ℕ)) *
      (((m + d).factorial : ℝ) * C_M ^ m * B_P ^ (d - 1)) * |Polynomial.aeval c Pn| := by
  let Sylv := sylvesterMatrix m d M Pn
  let SylvR : Matrix (Fin (m + d)) (Fin (m + d)) ℝ := Sylv.map (Int.castRingHom ℝ)
  have hdetR_eq : (Sylv.det : ℝ) = SylvR.det := (Int.castRingHom ℝ).map_det Sylv
  have hdetR_ge1 : (1 : ℝ) ≤ |SylvR.det| := by
    rw [← hdetR_eq]
    have h1 : (1 : ℤ) ≤ |Sylv.det| := Int.one_le_abs hdet_ne
    exact_mod_cast h1
  let vc : Fin (m + d) → ℝ := fun r => c ^ (r : ℕ)
  have hmul_vc : ∀ i : Fin (m + d),
      (Matrix.mulVec SylvR vc) i =
        if (i : ℕ) < m then 0
        else c ^ ((i : ℕ) - m) * Polynomial.aeval c Pn := by
    intro i
    simp only [Matrix.mulVec, dotProduct, vc]
    by_cases hi : (i : ℕ) < m
    · rw [if_pos hi]
      have hpoly : Polynomial.X ^ (i : ℕ) * M =
          ∑ r ∈ Finset.range (m + d),
            Polynomial.C ((Polynomial.X ^ (i : ℕ) * M).coeff r) * Polynomial.X ^ r :=
        eq_sum_range_of_coeff_eq_zero _ (m + d) fun r hr => by
          rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
          exact hM_coeff_hi (r - (i : ℕ)) (by omega)
      have haeval0 : ∑ r ∈ Finset.range (m + d),
          ((Polynomial.X ^ (i : ℕ) * M).coeff r : ℝ) * c ^ r = 0 := by
        have h1 := congr_arg (Polynomial.aeval c) hpoly
        simp only [map_mul, map_pow, Polynomial.aeval_X, hM_aeval, mul_zero,
          map_sum, Polynomial.aeval_C, map_intCast, eq_intCast] at h1
        exact h1.symm
      have hsum_fin : ∑ j : Fin (m + d), SylvR i j * c ^ (j : ℕ) =
          ∑ r ∈ Finset.range (m + d),
            (if (i : ℕ) ≤ r then (M.coeff (r - (i : ℕ)) : ℝ) else 0) * c ^ r := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [SylvR, Sylv, sylvesterMatrix, Matrix.map_apply, Matrix.of_apply, hi, ↓reduceIte]
        split_ifs <;> simp
      rw [hsum_fin]
      refine (Finset.sum_congr rfl fun r _ => ?_).trans haeval0
      rw [mul_comm (Polynomial.X ^ (i : ℕ)) M, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    · rw [if_neg hi]
      set l : ℕ := (i : ℕ) - m
      have hpoly : Polynomial.X ^ l * Pn =
          ∑ r ∈ Finset.range (m + d),
            Polynomial.C ((Polynomial.X ^ l * Pn).coeff r) * Polynomial.X ^ r :=
        eq_sum_range_of_coeff_eq_zero _ (m + d) fun r hr => by
          rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos (by omega)]
          exact hPn_coeff_hi (r - l) (by omega)
      have haeval1 : ∑ r ∈ Finset.range (m + d),
          ((Polynomial.X ^ l * Pn).coeff r : ℝ) * c ^ r = c ^ l * Polynomial.aeval c Pn := by
        have h1 := congr_arg (Polynomial.aeval c) hpoly
        simp only [map_mul, map_pow, Polynomial.aeval_X,
          map_sum, Polynomial.aeval_C, map_intCast, eq_intCast] at h1
        exact h1.symm
      rw [← haeval1]
      have hsum_fin : ∑ j : Fin (m + d), SylvR i j * c ^ (j : ℕ) =
          ∑ r ∈ Finset.range (m + d),
            (if l ≤ r then (Pn.coeff (r - l) : ℝ) else 0) * c ^ r := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [SylvR, Sylv, sylvesterMatrix, Matrix.map_apply, Matrix.of_apply, hi,
          ↓reduceIte, l]
        split_ifs <;> simp
      rw [hsum_fin]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_comm (Polynomial.X ^ l) Pn, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
  have h0_lt : 0 < m + d := by omega
  let idx0 : Fin (m + d) := ⟨0, h0_lt⟩
  have hcramer : SylvR.det =
      (∑ l : Fin d, SylvR.adjugate idx0 (Fin.natAdd m l) * c ^ (l : ℕ)) *
        Polynomial.aeval c Pn := by
    have h1 : (Matrix.mulVec SylvR.adjugate (Matrix.mulVec SylvR vc)) idx0 = SylvR.det := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
      simp [vc, idx0]
    rw [← h1]
    change ∑ j : Fin (m + d), SylvR.adjugate idx0 j * Matrix.mulVec SylvR vc j = _
    rw [Fin.sum_univ_add]
    have hfirst : ∑ k : Fin m,
        SylvR.adjugate idx0 (Fin.castAdd d k) * (Matrix.mulVec SylvR vc) (Fin.castAdd d k) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [hmul_vc, Fin.val_castAdd, k.2]
    rw [hfirst, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hmul_vc]
    have hnotlt : ¬ (m + (l : ℕ) < m) := by omega
    have hsub : m + (l : ℕ) - m = (l : ℕ) := by omega
    simp only [Fin.val_natAdd, hnotlt, ↓reduceIte, hsub]
    ring
  have hadj_le : ∀ l : Fin d,
      |SylvR.adjugate idx0 (Fin.natAdd m l)| ≤
        ((m + d).factorial : ℝ) * C_M ^ m * B_P ^ (d - 1) := by
    intro l
    rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply']
    set Bmat : Matrix (Fin (m + d)) (Fin (m + d)) ℝ :=
      SylvR.updateRow (Fin.natAdd m l) (Pi.single idx0 1)
    let rowB : Fin (m + d) → ℝ := fun i =>
      if (i : ℕ) < m then C_M
      else if i = Fin.natAdd m l then 1
      else B_P
    have hB_le : ∀ i j : Fin (m + d), |Bmat i j| ≤ rowB i := by
      intro i j
      dsimp only [Bmat, rowB]
      by_cases hi : (i : ℕ) < m
      · rw [if_pos hi]
        have hne : i ≠ Fin.natAdd m l := by
          intro heq
          have := congr_arg Fin.val heq
          simp only [Fin.val_natAdd] at this
          omega
        rw [Matrix.updateRow_ne hne]
        simp only [SylvR, Sylv, sylvesterMatrix, Matrix.map_apply, Matrix.of_apply, hi, ↓reduceIte]
        split_ifs
        · simpa using hM_coeff_le _
        · simp; linarith
      · rw [if_neg hi]
        by_cases heq : i = Fin.natAdd m l
        · rw [if_pos heq, heq, Matrix.updateRow_self]
          by_cases hj : j = idx0
          · simp [hj]
          · simp [Pi.single_eq_of_ne hj]
        · rw [if_neg heq, Matrix.updateRow_ne heq]
          simp only [SylvR, Sylv, sylvesterMatrix, Matrix.map_apply, Matrix.of_apply, hi,
            ↓reduceIte]
          split_ifs
          · simpa using hPn_coeff_le _
          · simp; exact hBP_nn
    have hprod_rowB : ∏ i : Fin (m + d), rowB i = C_M ^ m * B_P ^ (d - 1) := by
      rw [Fin.prod_univ_add]
      have h1 : ∏ k : Fin m, rowB (Fin.castAdd d k) = C_M ^ m := by
        have : ∀ k : Fin m, rowB (Fin.castAdd d k) = C_M := fun k => by
          simp [rowB, Fin.val_castAdd, k.2]
        simp [this]
      have h2 : ∏ j : Fin d, rowB (Fin.natAdd m j) = B_P ^ (d - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
        have hl_val : rowB (Fin.natAdd m l) = 1 := by
          dsimp only [rowB]
          rw [if_neg (by simp only [Fin.val_natAdd]; omega), if_pos rfl]
        rw [hl_val, one_mul]
        have hrest : ∀ j ∈ Finset.univ.erase l, rowB (Fin.natAdd m j) = B_P := by
          intro j hj
          have hne : j ≠ l := (Finset.mem_erase.mp hj).1
          dsimp only [rowB]
          rw [if_neg (by simp only [Fin.val_natAdd]; omega),
            if_neg (fun heq => hne (by
              have := congr_arg Fin.val heq
              simp only [Fin.val_natAdd] at this
              exact Fin.ext (by omega)))]
        rw [Finset.prod_congr rfl hrest, Finset.prod_const]
        have hcard : (Finset.univ.erase l : Finset (Fin d)).card = d - 1 := by
          simp [Finset.card_erase_of_mem]
        rw [hcard]
      rw [h1, h2]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => ∏ i : Fin (m + d), rowB i) fun σ _ => ?_).trans ?_
    · have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [abs_mul, hsign, one_mul, Finset.abs_prod]
      refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
      simpa [Matrix.transpose_apply] using hB_le i (σ i)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, hprod_rowB]
      exact le_of_eq (by ring)
  have hsum_le : |∑ l : Fin d, SylvR.adjugate idx0 (Fin.natAdd m l) * c ^ (l : ℕ)| ≤
      (∑ l : Fin d, |c| ^ (l : ℕ)) * (((m + d).factorial : ℝ) * C_M ^ m * B_P ^ (d - 1)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ l : Fin d, |SylvR.adjugate idx0 (Fin.natAdd m l) * c ^ (l : ℕ)|
        ≤ ∑ l : Fin d,
            (((m + d).factorial : ℝ) * C_M ^ m * B_P ^ (d - 1)) * |c| ^ (l : ℕ) := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_right (hadj_le l) (by positivity)
      _ = (∑ l : Fin d, |c| ^ (l : ℕ)) *
            (((m + d).factorial : ℝ) * C_M ^ m * B_P ^ (d - 1)) := by
          rw [← Finset.mul_sum, mul_comm]
  calc
    (1 : ℝ) ≤ |SylvR.det| := hdetR_ge1
    _ = |∑ l : Fin d, SylvR.adjugate idx0 (Fin.natAdd m l) * c ^ (l : ℕ)| *
          |Polynomial.aeval c Pn| := by rw [hcramer, abs_mul]
    _ ≤ (∑ l : Fin d, |c| ^ (l : ℕ)) *
          (((m + d).factorial : ℝ) * C_M ^ m * B_P ^ (d - 1)) *
          |Polynomial.aeval c Pn| :=
        mul_le_mul_of_nonneg_right hsum_le (abs_nonneg _)

/-! ### Part 4: Main transcendence proof -/

theorem main_proof : Transcendental ℚ OMA.S_oeis_a275975.c := by
  set c : ℝ := OMA.S_oeis_a275975.c
  intro h_alg
  have h_int : IsIntegral ℚ c := h_alg.isIntegral
  set μ : Polynomial ℚ := minpoly ℚ c
  have hμ_ne : μ ≠ 0 := minpoly.ne_zero h_int
  have hμ_aeval : Polynomial.aeval c μ = 0 := minpoly.aeval ℚ c
  set d : ℕ := μ.natDegree
  have hd_pos : 0 < d := minpoly.natDegree_pos h_int
  -- Clear denominators of `μ` to obtain `M : Polynomial ℤ`
  set D_μ : ℕ := ∏ i ∈ μ.support, (μ.coeff i).den
  have hDμ_pos : 0 < D_μ := Finset.prod_pos fun i _ => Nat.pos_of_ne_zero (Rat.den_nz _)
  have hDμ_ne : (D_μ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDμ_pos.ne'
  set M : Polynomial ℤ :=
    ∑ i ∈ μ.support,
      Polynomial.C ((μ.coeff i).num * ((D_μ / (μ.coeff i).den : ℕ) : ℤ)) * Polynomial.X ^ i
  have hM_map : M.map (algebraMap ℤ ℚ) = Polynomial.C (D_μ : ℚ) * μ := by
    ext r
    simp only [M, Polynomial.coeff_map, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [map_sum]
    by_cases hr : r ∈ μ.support
    · rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, mul_one, eq_intCast]
        exact rat_mul_den_dvd (μ.coeff r) D_μ (Finset.dvd_prod_of_mem _ hr)
      · intro b _ hne
        simp [Ne.symm hne]
      · intro hmem; exact absurd hr hmem
    · rw [Polynomial.notMem_support_iff.mp hr, mul_zero]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : r ≠ b := fun h => hr (h ▸ hb)
      simp [hne]
  have hM_aeval : Polynomial.aeval c M = 0 := by
    have h1 : Polynomial.aeval c (M.map (algebraMap ℤ ℚ)) = Polynomial.aeval c M :=
      Polynomial.aeval_map_algebraMap ℚ c M
    rw [← h1, hM_map, map_mul, Polynomial.aeval_C, hμ_aeval, mul_zero]
  have hM_coeff_hi : ∀ r > d, M.coeff r = 0 := by
    intro r hr
    have h1 := congr_arg (fun p : Polynomial ℚ => p.coeff r) hM_map
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast] at h1
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr, mul_zero] at h1
    exact Int.cast_eq_zero.mp h1
  -- Set `m = 2 * d` and construct the auxiliary integer bivariate polynomial `p`
  set m : ℕ := 2 * d
  set N : ℕ := (m + 1) ^ 2 - 1
  have hN_lt : Fintype.card (Fin N) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simp only [Fintype.card_fin, Fintype.card_prod, N, sq]
    have hpos : 0 < (m + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m)
    omega
  let L : (Fin (m + 1) × Fin (m + 1) → ℚ) →ₗ[ℚ] (Fin N → ℚ) :=
    { toFun := fun q r =>
        PowerSeries.coeff (r : ℕ)
          (∑ ij : Fin (m + 1) × Fin (m + 1),
            PowerSeries.C (q ij) * PowerSeries.X ^ (ij.1 : ℕ) * G ^ (ij.2 : ℕ))
      map_add' := fun q1 q2 => by
        ext r
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a q => by
        ext r
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul,
          mul_assoc, ← Finset.mul_sum, PowerSeries.coeff_C_mul] }
  obtain ⟨p0, hp0_ne, hp0_ker⟩ := exists_ne_zero_ker_of_card_lt hN_lt L
  set D_p : ℕ := ∏ ij : Fin (m + 1) × Fin (m + 1), (p0 ij).den
  have hDp_pos : 0 < D_p := Finset.prod_pos fun _ _ => Nat.pos_of_ne_zero (Rat.den_nz _)
  have hDp_ne : (D_p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDp_pos.ne'
  let p : Fin (m + 1) × Fin (m + 1) → ℤ :=
    fun ij => (p0 ij).num * ((D_p / (p0 ij).den : ℕ) : ℤ)
  have hp_cast : ∀ ij, (p ij : ℚ) = (D_p : ℚ) * p0 ij := fun ij =>
    rat_mul_den_dvd (p0 ij) D_p (Finset.dvd_prod_of_mem _ (Finset.mem_univ ij))
  have hp_ne : ∃ ij, p ij ≠ 0 := by
    have ⟨ij, hij⟩ : ∃ ij, p0 ij ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hp0_ne (funext hall)
    refine ⟨ij, fun h0 => ?_⟩
    have h1 := hp_cast ij
    rw [h0, Int.cast_zero] at h1
    exact mul_ne_zero hDp_ne hij h1.symm
  -- Formal power series `F = E(X, G)`
  set F : PowerSeries ℚ :=
    ∑ ij : Fin (m + 1) × Fin (m + 1),
      PowerSeries.C (p ij : ℚ) * PowerSeries.X ^ (ij.1 : ℕ) * G ^ (ij.2 : ℕ)
  have hF_vanish : ∀ r < N, PowerSeries.coeff r F = 0 := by
    intro r hr
    have h1 : F = PowerSeries.C (D_p : ℚ) *
        ∑ ij : Fin (m + 1) × Fin (m + 1),
          PowerSeries.C (p0 ij) * PowerSeries.X ^ (ij.1 : ℕ) * G ^ (ij.2 : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [hp_cast ij, map_mul]; ring
    rw [h1, PowerSeries.coeff_C_mul]
    have h2 : L p0 ⟨r, hr⟩ = 0 := congr_fun hp0_ker ⟨r, hr⟩
    dsimp [L] at h2
    rw [h2, mul_zero]
  have hF_ne : F ≠ 0 := by
    let P_aux : Polynomial (Polynomial ℚ) :=
      ∑ j : Fin (m + 1),
        Polynomial.C (∑ i : Fin (m + 1), Polynomial.C (p (i, j) : ℚ) * Polynomial.X ^ (i : ℕ)) *
          Polynomial.X ^ (j : ℕ)
    have hP_aux_ne : P_aux ≠ 0 := by
      rcases hp_ne with ⟨⟨i0, j0⟩, hij0⟩
      intro h0
      have h1 : (P_aux.coeff (j0 : ℕ)).coeff (i0 : ℕ) = 0 := by rw [h0]; simp
      have h2 : P_aux.coeff (j0 : ℕ) =
          ∑ i : Fin (m + 1), Polynomial.C (p (i, j0) : ℚ) * Polynomial.X ^ (i : ℕ) := by
        simp only [P_aux, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single j0]
        · simp
        · intro j _ hne
          rw [if_neg (fun heq => hne (Fin.ext heq.symm)), mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ j0) hmem
      rw [h2, Polynomial.finsetSum_coeff] at h1
      rw [Finset.sum_eq_single i0] at h1
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at h1
        exact hij0 (Int.cast_eq_zero.mp h1)
      · intro i _ hne
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [if_neg (fun heq => hne (Fin.ext heq.symm)), mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i0) hmem
    have hP_aux_eval : evalPS P_aux G = F := by
      simp only [evalPS, P_aux, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
        Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.coeToPowerSeries.ringHom_apply]
      have hinner : ∀ j : Fin (m + 1),
          ((∑ i : Fin (m + 1), Polynomial.C (p (i, j) : ℚ) * Polynomial.X ^ (i : ℕ) :
              Polynomial ℚ) : PowerSeries ℚ) =
            ∑ i : Fin (m + 1), PowerSeries.C (p (i, j) : ℚ) * PowerSeries.X ^ (i : ℕ) := by
        intro j
        rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
          Polynomial.coe_C, Polynomial.coe_X]
      simp_rw [hinner, Finset.sum_mul]
      change ∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
          PowerSeries.C (p (i, j) : ℚ) * PowerSeries.X ^ (i : ℕ) * G ^ (j : ℕ) =
        ∑ ij : Fin (m + 1) × Fin (m + 1),
          PowerSeries.C (p ij : ℚ) * PowerSeries.X ^ (ij.1 : ℕ) * G ^ (ij.2 : ℕ)
      exact (Fintype.sum_prod_type_right (fun ij : Fin (m + 1) × Fin (m + 1) =>
        PowerSeries.C (p ij : ℚ) * PowerSeries.X ^ (ij.1 : ℕ) * G ^ (ij.2 : ℕ))).symm
    rw [← hP_aux_eval]
    exact G_transcendental_poly P_aux hP_aux_ne
  have hex_coeff : ∃ r : ℕ, PowerSeries.coeff r F ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF_ne (PowerSeries.ext fun r => by rw [h r, map_zero])
  classical
  set ω : ℕ := Nat.find hex_coeff
  set cω : ℚ := PowerSeries.coeff ω F
  have hcω_ne : cω ≠ 0 := Nat.find_spec hex_coeff
  have hF_lt_ω : ∀ r < ω, PowerSeries.coeff r F = 0 := fun r hr =>
    not_not.mp (Nat.find_min hex_coeff hr)
  have hω_ge_N : N ≤ ω := by
    by_contra hlt
    push_neg at hlt
    exact hcω_ne (hF_vanish ω hlt)
  -- Analytic step: truncate `G` at `K0 = ω + 1`
  let E_eval : ℝ → ℝ → ℝ := fun x y =>
    ∑ ij : Fin (m + 1) × Fin (m + 1), (p ij : ℝ) * x ^ (ij.1 : ℕ) * y ^ (ij.2 : ℕ)
  set K0 : ℕ := ω + 1
  set P_trunc : Polynomial ℚ :=
    ∑ k ∈ Finset.range K0, Polynomial.C ((-1 : ℚ) ^ k) * Polynomial.X ^ (2 ^ k)
  have hPtrunc_agree : ∀ r ≤ ω, PowerSeries.coeff r (P_trunc : PowerSeries ℚ) =
      PowerSeries.coeff r G := by
    intro r hr
    rw [Polynomial.coeff_coe]
    simp only [P_trunc, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hpow : ∃ k : ℕ, r = 2 ^ k
    · rcases hpow with ⟨k, hk⟩
      have hk_lt : k < K0 := by
        have h1 : k < 2 ^ k := Nat.lt_two_pow_self
        omega
      rw [Finset.sum_eq_single k]
      · rw [if_pos hk, mul_one, hk, coeff_G_two_pow]
      · intro k' _ hne
        have : r ≠ 2 ^ k' := by
          rw [hk]
          intro heq
          exact hne (Nat.pow_right_injective (by norm_num) heq).symm
        rw [if_neg this, mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr hk_lt) hmem
    · rw [coeff_G_eq_zero_of_not_two_pow hpow]
      apply Finset.sum_eq_zero
      intro k _
      have : r ≠ 2 ^ k := fun heq => hpow ⟨k, heq⟩
      rw [if_neg this, mul_zero]
  set E_trunc : Polynomial ℚ :=
    ∑ ij : Fin (m + 1) × Fin (m + 1),
      Polynomial.C (p ij : ℚ) * Polynomial.X ^ (ij.1 : ℕ) * P_trunc ^ (ij.2 : ℕ)
  have hEtrunc_agree : ∀ r ≤ ω, E_trunc.coeff r = PowerSeries.coeff r F := by
    intro r hr
    rw [← Polynomial.coeff_coe]
    have hEcoe : (E_trunc : PowerSeries ℚ) =
        ∑ ij : Fin (m + 1) × Fin (m + 1),
          PowerSeries.C (p ij : ℚ) * PowerSeries.X ^ (ij.1 : ℕ) *
            (P_trunc : PowerSeries ℚ) ^ (ij.2 : ℕ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
      refine Finset.sum_congr rfl fun ij _ => ?_
      simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C, Polynomial.coe_X]
    rw [hEcoe, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ij _ => ?_
    refine coeff_mul_eq_of_coeff_eq_le (fun _ _ => rfl)
      (coeff_pow_eq_of_coeff_eq_le hPtrunc_agree (ij.2 : ℕ)) r hr
  have hEtrunc_aeval : ∀ z : ℝ,
      E_eval z (Polynomial.aeval z P_trunc) = Polynomial.aeval z E_trunc := by
    intro z
    simp only [E_trunc, E_eval, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun ij _ => ?_
    simp
  have hω_le_deg : ω ≤ E_trunc.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hEtrunc_agree ω le_rfl]
    exact hcω_ne
  set C_tail : ℝ :=
    ∑ r ∈ Finset.range (E_trunc.natDegree + 1), |(E_trunc.coeff r : ℝ)|
  have hEtrunc_err : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
      |Polynomial.aeval z E_trunc - (cω : ℝ) * z ^ ω| ≤ C_tail * z ^ (ω + 1) := by
    intro z hz0 hz1
    have hsum_eq : Polynomial.aeval z E_trunc =
        ∑ r ∈ Finset.range (E_trunc.natDegree + 1), (E_trunc.coeff r : ℝ) * z ^ r := by
      have h1 := eq_sum_range_of_coeff_eq_zero E_trunc (E_trunc.natDegree + 1)
        (fun r hr => Polynomial.coeff_eq_zero_of_natDegree_lt hr)
      conv_lhs => rw [h1]
      simp [map_sum, map_mul, map_pow]
    rw [hsum_eq]
    have hsub_eq : (∑ r ∈ Finset.range (E_trunc.natDegree + 1), (E_trunc.coeff r : ℝ) * z ^ r) -
        (cω : ℝ) * z ^ ω =
        ∑ r ∈ Finset.range (E_trunc.natDegree + 1),
          if r ≥ ω + 1 then (E_trunc.coeff r : ℝ) * z ^ r else 0 := by
      have hsplit : ∑ r ∈ Finset.range (E_trunc.natDegree + 1), (E_trunc.coeff r : ℝ) * z ^ r =
          (cω : ℝ) * z ^ ω +
            ∑ r ∈ Finset.range (E_trunc.natDegree + 1),
              if r ≥ ω + 1 then (E_trunc.coeff r : ℝ) * z ^ r else 0 := by
        have hmem : ω ∈ Finset.range (E_trunc.natDegree + 1) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ hmem]
        have hωterm : (E_trunc.coeff ω : ℝ) * z ^ ω = (cω : ℝ) * z ^ ω := by
          rw [hEtrunc_agree ω le_rfl]
        rw [hωterm]
        congr 1
        rw [← Finset.add_sum_erase _ _ hmem, if_neg (by omega), zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr_ne : r ≠ ω := (Finset.mem_erase.mp hr).1
        by_cases hge : r ≥ ω + 1
        · rw [if_pos hge]
        · rw [if_neg hge]
          have hlt : r < ω := by omega
          rw [hEtrunc_agree r hlt.le, hF_lt_ω r hlt, Rat.cast_zero, zero_mul]
      linarith
    rw [hsub_eq]
    calc
      |∑ r ∈ Finset.range (E_trunc.natDegree + 1),
          if r ≥ ω + 1 then (E_trunc.coeff r : ℝ) * z ^ r else 0|
        ≤ ∑ r ∈ Finset.range (E_trunc.natDegree + 1),
            |if r ≥ ω + 1 then (E_trunc.coeff r : ℝ) * z ^ r else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ Finset.range (E_trunc.natDegree + 1), |(E_trunc.coeff r : ℝ)| * z ^ (ω + 1) := by
          refine Finset.sum_le_sum fun r _ => ?_
          split_ifs with hge
          · rw [abs_mul, abs_of_nonneg (pow_nonneg hz0 _)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hz0 (by linarith) hge) (abs_nonneg _)
          · rw [abs_zero]
            exact mul_nonneg (abs_nonneg _) (pow_nonneg hz0 _)
      _ = C_tail * z ^ (ω + 1) := by rw [← Finset.sum_mul]
  have hg_trunc_err : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
      |g z - Polynomial.aeval z P_trunc| ≤ 2 * z ^ (ω + 1) := by
    intro z hz0 hz1
    have hPval : Polynomial.aeval z P_trunc =
        ∑ k ∈ Finset.range K0, (-1 : ℝ) ^ k * z ^ (2 ^ k) := by
      simp [P_trunc, map_sum, map_mul, map_pow]
    rw [hPval]
    have hs := summable_g_term hz0 hz1
    have hsplit := hs.sum_add_tsum_nat_add K0
    have hdiff : g z - ∑ k ∈ Finset.range K0, (-1 : ℝ) ^ k * z ^ (2 ^ k) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + K0) * z ^ (2 ^ (k + K0)) := by
      unfold g; linarith [hsplit]
    rw [hdiff, ← Real.norm_eq_abs, mul_comm 2 (z ^ (ω + 1))]
    refine tsum_of_norm_bounded (hasSum_geometric_two.mul_left (z ^ (ω + 1))) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (pow_nonneg hz0 _)]
    have hexp : ω + 1 + k ≤ 2 ^ (k + K0) := by
      have hK0 : ω + 1 ≤ 2 ^ K0 := by
        have : K0 < 2 ^ K0 := Nat.lt_two_pow_self
        omega
      have hstep : ∀ t : ℕ, 2 ^ K0 + t ≤ 2 ^ (t + K0) := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          have : 2 ^ (t + 1 + K0) = 2 * 2 ^ (t + K0) := by
            rw [show t + 1 + K0 = (t + K0) + 1 by omega, pow_succ']
          have hpos : 1 ≤ 2 ^ (t + K0) := Nat.one_le_pow _ _ (by norm_num)
          omega
      have := hstep k
      omega
    calc
      z ^ (2 ^ (k + K0)) ≤ z ^ (ω + 1 + k) :=
        pow_le_pow_of_le_one hz0 (by linarith) hexp
      _ = z ^ (ω + 1) * z ^ k := pow_add z (ω + 1) k
      _ ≤ z ^ (ω + 1) * (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz1 k) (pow_nonneg hz0 _)
  have hPtrunc_le_two : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
      |Polynomial.aeval z P_trunc| ≤ 2 := by
    intro z hz0 hz1
    have hPval : Polynomial.aeval z P_trunc =
        ∑ k ∈ Finset.range K0, (-1 : ℝ) ^ k * z ^ (2 ^ k) := by
      simp [P_trunc, map_sum, map_mul, map_pow]
    rw [hPval]
    calc
      |∑ k ∈ Finset.range K0, (-1 : ℝ) ^ k * z ^ (2 ^ k)|
        ≤ ∑ k ∈ Finset.range K0, |(-1 : ℝ) ^ k * z ^ (2 ^ k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range K0, (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (pow_nonneg hz0 _)]
          exact (pow_le_pow_left₀ hz0 hz1 _).trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le)
      _ ≤ 2 := sum_geometric_two_le K0
  set C_lip : ℝ :=
    ∑ ij : Fin (m + 1) × Fin (m + 1), |(p ij : ℝ)| * ((ij.2 : ℕ) : ℝ) * (2 : ℝ) ^ (ij.2 : ℕ)
  have hE_lip : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
      |E_eval z (g z) - E_eval z (Polynomial.aeval z P_trunc)| ≤
        C_lip * |g z - Polynomial.aeval z P_trunc| := by
    intro z hz0 hz1
    have hdiff : E_eval z (g z) - E_eval z (Polynomial.aeval z P_trunc) =
        ∑ ij : Fin (m + 1) × Fin (m + 1),
          (p ij : ℝ) * z ^ (ij.1 : ℕ) *
            ((g z) ^ (ij.2 : ℕ) - (Polynomial.aeval z P_trunc) ^ (ij.2 : ℕ)) := by
      simp only [E_eval, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ij _ => by ring
    rw [hdiff]
    calc
      |∑ ij : Fin (m + 1) × Fin (m + 1),
          (p ij : ℝ) * z ^ (ij.1 : ℕ) *
            ((g z) ^ (ij.2 : ℕ) - (Polynomial.aeval z P_trunc) ^ (ij.2 : ℕ))|
        ≤ ∑ ij : Fin (m + 1) × Fin (m + 1),
            |(p ij : ℝ) * z ^ (ij.1 : ℕ) *
              ((g z) ^ (ij.2 : ℕ) - (Polynomial.aeval z P_trunc) ^ (ij.2 : ℕ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ ij : Fin (m + 1) × Fin (m + 1),
            |(p ij : ℝ)| * ((ij.2 : ℕ) : ℝ) * (2 : ℝ) ^ (ij.2 : ℕ) *
              |g z - Polynomial.aeval z P_trunc| := by
          refine Finset.sum_le_sum fun ij _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hz0 _)]
          have hzpow : z ^ (ij.1 : ℕ) ≤ 1 := pow_le_one₀ hz0 (by linarith)
          have hpow := abs_pow_sub_pow_le (abs_g_le_two hz0 hz1)
            (hPtrunc_le_two z hz0 hz1) (ij.2 : ℕ)
          have h1 : |(p ij : ℝ)| * z ^ (ij.1 : ℕ) ≤ |(p ij : ℝ)| := by
            nlinarith [abs_nonneg (p ij : ℝ)]
          calc
            |(p ij : ℝ)| * z ^ (ij.1 : ℕ) *
                |(g z) ^ (ij.2 : ℕ) - (Polynomial.aeval z P_trunc) ^ (ij.2 : ℕ)|
              ≤ |(p ij : ℝ)| * (((ij.2 : ℕ) : ℝ) * (2 : ℝ) ^ (ij.2 : ℕ) *
                  |g z - Polynomial.aeval z P_trunc|) :=
                mul_le_mul h1 hpow (abs_nonneg _) (abs_nonneg _)
            _ = |(p ij : ℝ)| * ((ij.2 : ℕ) : ℝ) * (2 : ℝ) ^ (ij.2 : ℕ) *
                  |g z - Polynomial.aeval z P_trunc| := by ring
      _ = C_lip * |g z - Polynomial.aeval z P_trunc| := by rw [← Finset.sum_mul]
  set C_err : ℝ := C_tail + 2 * C_lip
  have hC_lip_nn : 0 ≤ C_lip := Finset.sum_nonneg fun ij _ => by positivity
  have hE_asymp : ∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 →
      |E_eval z (g z) - (cω : ℝ) * z ^ ω| ≤ C_err * z * z ^ ω := by
    intro z hz0 hz1
    have htri : |E_eval z (g z) - (cω : ℝ) * z ^ ω| ≤
        |E_eval z (g z) - E_eval z (Polynomial.aeval z P_trunc)| +
        |Polynomial.aeval z E_trunc - (cω : ℝ) * z ^ ω| := by
      rw [← hEtrunc_aeval z]
      exact abs_sub_le _ _ _
    have h1 := hE_lip z hz0 hz1
    have h2 := hg_trunc_err z hz0 hz1
    have h3 := hEtrunc_err z hz0 hz1
    have h12 : |E_eval z (g z) - E_eval z (Polynomial.aeval z P_trunc)| ≤
        2 * C_lip * z ^ (ω + 1) := by
      calc
        |E_eval z (g z) - E_eval z (Polynomial.aeval z P_trunc)|
          ≤ C_lip * |g z - Polynomial.aeval z P_trunc| := h1
        _ ≤ C_lip * (2 * z ^ (ω + 1)) := mul_le_mul_of_nonneg_left h2 hC_lip_nn
        _ = 2 * C_lip * z ^ (ω + 1) := by ring
    have hpow : z ^ (ω + 1) = z * z ^ ω := pow_succ' z ω
    rw [hpow] at h12 h3
    have hsum : 2 * C_lip * (z * z ^ ω) + C_tail * (z * z ^ ω) = C_err * z * z ^ ω := by
      simp only [C_err]; ring
    linarith [htri, h12, h3, hsum]
  -- Choose `N0 ≥ 1` so `z_n = (1/2)^(2^n)` satisfies `C_err * z_n ≤ |cω| / 2`
  have hcω_pos : 0 < |(cω : ℝ)| := abs_pos.mpr (Rat.cast_ne_zero.mpr hcω_ne)
  have hC_err_nn : 0 ≤ C_err := by
    have : 0 ≤ C_tail := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  set N0 : ℕ := max 1 (Nat.ceil (2 * C_err / |(cω : ℝ)|) + 1)
  have hz_small : ∀ n ≥ N0,
      let zn : ℝ := (1 / 2 : ℝ) ^ (2 ^ n)
      E_eval zn (g zn) ≠ 0 ∧ |E_eval zn (g zn)| ≤ 2 * |(cω : ℝ)| * zn ^ ω := by
    intro n hn
    dsimp only
    set zn : ℝ := (1 / 2 : ℝ) ^ (2 ^ n)
    have hzn_pos : 0 < zn := by positivity
    have hzn_le : zn ≤ 1 / 2 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
      simpa [zn] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) h1
    have h2n_gt : (2 * C_err / |(cω : ℝ)|) < ((2 ^ (2 ^ n) : ℕ) : ℝ) := by
      have h1 : (2 * C_err / |(cω : ℝ)|) ≤ (Nat.ceil (2 * C_err / |(cω : ℝ)|) : ℝ) :=
        Nat.le_ceil _
      have h2 : Nat.ceil (2 * C_err / |(cω : ℝ)|) < n := by omega
      have h3 : n < 2 ^ n := Nat.lt_two_pow_self
      have h4 : 2 ^ n < 2 ^ (2 ^ n) := Nat.lt_two_pow_self
      have h5 : Nat.ceil (2 * C_err / |(cω : ℝ)|) < 2 ^ (2 ^ n) := by omega
      exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr h5)
    have hCerr_zn : C_err * zn ≤ |(cω : ℝ)| / 2 := by
      have hzn_eq : zn = 1 / ((2 ^ (2 ^ n) : ℕ) : ℝ) := by
        simp [zn, one_div_pow]
      rw [hzn_eq]
      have hden_pos : (0 : ℝ) < ((2 ^ (2 ^ n) : ℕ) : ℝ) := by positivity
      have hmul : 2 * C_err < |(cω : ℝ)| * ((2 ^ (2 ^ n) : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hcω_pos).mp h2n_gt
        linarith
      rw [mul_one_div, div_le_iff₀ hden_pos]
      linarith
    have hasymp := hE_asymp zn hzn_pos.le hzn_le
    have hbound : |E_eval zn (g zn) - (cω : ℝ) * zn ^ ω| ≤ (|(cω : ℝ)| / 2) * zn ^ ω := by
      calc
        |E_eval zn (g zn) - (cω : ℝ) * zn ^ ω|
          ≤ C_err * zn * zn ^ ω := hasymp
        _ ≤ (|(cω : ℝ)| / 2) * zn ^ ω :=
          mul_le_mul_of_nonneg_right hCerr_zn (pow_nonneg hzn_pos.le _)
    have hlow : (|(cω : ℝ)| / 2) * zn ^ ω ≤ |E_eval zn (g zn)| := by
      have h1 := abs_sub_abs_le_abs_sub ((cω : ℝ) * zn ^ ω) (E_eval zn (g zn))
      rw [abs_sub_comm, abs_mul, abs_of_nonneg (pow_nonneg hzn_pos.le _)] at h1
      linarith
    have hup : |E_eval zn (g zn)| ≤ 2 * |(cω : ℝ)| * zn ^ ω := by
      have h1 := abs_sub_abs_le_abs_sub (E_eval zn (g zn)) ((cω : ℝ) * zn ^ ω)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hzn_pos.le _)] at h1
      have : 0 ≤ |(cω : ℝ)| * zn ^ ω := by positivity
      linarith
    refine ⟨?_, hup⟩
    have hpos_val : 0 < |E_eval zn (g zn)| := lt_of_lt_of_le (by positivity) hlow
    exact abs_pos.mp hpos_val
  -- Step 4: Sylvester resultant lower bound for every `n ≥ N0`
  set C_M : ℝ := max 1 (∑ r ∈ Finset.range (d + 1), |(M.coeff r : ℝ)|)
  have hCM_ge1 : 1 ≤ C_M := le_max_left _ _
  have hM_coeff_le : ∀ r : ℕ, |(M.coeff r : ℝ)| ≤ C_M := by
    intro r
    by_cases hr : r ≤ d
    · have hmem : r ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
      have h1 : |(M.coeff r : ℝ)| ≤ ∑ s ∈ Finset.range (d + 1), |(M.coeff s : ℝ)| :=
        Finset.single_le_sum (f := fun s => |(M.coeff s : ℝ)|) (fun s _ => abs_nonneg _) hmem
      exact h1.trans (le_max_right _ _)
    · rw [hM_coeff_hi r (by omega), Int.cast_zero, abs_zero]
      linarith
  set C2 : ℝ := max 1 ((∑ ij : Fin (m + 1) × Fin (m + 1), |(p ij : ℝ)|) * (3 : ℝ) ^ m)
  have hC2_ge1 : 1 ≤ C2 := le_max_left _ _
  set C3 : ℝ := (∑ l : Fin d, |c| ^ (l : ℕ)) *
    (((m + d).factorial : ℝ) * C_M ^ m * C2 ^ (d - 1))
  have hC3_nn : 0 ≤ C3 := by
    have h1 : 0 ≤ ∑ l : Fin d, |c| ^ (l : ℕ) := Finset.sum_nonneg fun _ _ => by positivity
    positivity
  set C4 : ℝ := C3 * (2 * |(cω : ℝ)|)
  have hmain_bound : ∀ n ≥ N0, (2 : ℝ) ^ (2 ^ (n - 1)) ≤ C4 := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    set q : ℕ := 2 ^ (n - 1)
    have h2n_eq : 2 ^ n = 2 * q := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    set zn : ℝ := (1 / 2 : ℝ) ^ (2 ^ n)
    obtain ⟨hE_ne, hE_up⟩ := hz_small n hn
    obtain ⟨Pn, hPn_aeval, hPn_coeff_hi, hPn_coeff_le⟩ :=
      pn_step_construct p (le_max_right _ _) hn1
    have hPn_aeval' : Polynomial.aeval c Pn = (2 : ℝ) ^ (3 * m * q) * E_eval zn (g zn) := hPn_aeval
    have hPn_aeval_ne : Polynomial.aeval c Pn ≠ 0 := by
      rw [hPn_aeval']
      exact mul_ne_zero (by positivity) hE_ne
    have hSylv_det_ne : (sylvesterMatrix m d M Pn).det ≠ 0 :=
      sylvesterMatrix_det_ne_zero hμ_ne (fun B hB => minpoly.dvd ℚ c hB) rfl hDμ_ne hM_map
        hM_aeval hM_coeff_hi hPn_aeval_ne hPn_coeff_hi
    have hBP_nn : 0 ≤ C2 * (2 : ℝ) ^ (3 * m * q) :=
      mul_nonneg (by linarith) (by positivity)
    have h1_raw :=
      sylvesterMatrix_lower_bound (B_P := C2 * (2 : ℝ) ^ (3 * m * q))
        hd_pos hM_aeval hM_coeff_hi hPn_coeff_hi hSylv_det_ne
        hCM_ge1 hBP_nn hM_coeff_le hPn_coeff_le
    have hPn_abs : |Polynomial.aeval c Pn| = (2 : ℝ) ^ (3 * m * q) * |E_eval zn (g zn)| := by
      rw [hPn_aeval', abs_mul, abs_of_nonneg (by positivity)]
    have hpow_d : ((2 : ℝ) ^ (3 * m * q)) ^ (d - 1) * (2 : ℝ) ^ (3 * m * q) =
        (2 : ℝ) ^ (3 * m * d * q) := by
      rw [← pow_succ, Nat.sub_add_cancel hd_pos, ← pow_mul]
      congr 1; ring
    have hzn_ω : zn ^ ω = 1 / (2 : ℝ) ^ (2 * ω * q) := by
      simp only [zn, h2n_eq, one_div_pow, ← pow_mul]
      congr 2; ring
    have h2_le : (1 : ℝ) ≤ C4 * (2 : ℝ) ^ (3 * m * d * q) * (1 / (2 : ℝ) ^ (2 * ω * q)) := by
      calc
        (1 : ℝ) ≤ (∑ l : Fin d, |c| ^ (l : ℕ)) *
            (((m + d).factorial : ℝ) * C_M ^ m * (C2 * (2 : ℝ) ^ (3 * m * q)) ^ (d - 1)) *
            |Polynomial.aeval c Pn| := h1_raw
        _ = C3 * (((2 : ℝ) ^ (3 * m * q)) ^ (d - 1) * (2 : ℝ) ^ (3 * m * q)) *
            |E_eval zn (g zn)| := by
            rw [hPn_abs, mul_pow]; simp only [C3]; ring
        _ = C3 * (2 : ℝ) ^ (3 * m * d * q) * |E_eval zn (g zn)| := by rw [hpow_d]
        _ ≤ C3 * (2 : ℝ) ^ (3 * m * d * q) * (2 * |(cω : ℝ)| * zn ^ ω) :=
            mul_le_mul_of_nonneg_left hE_up (by positivity)
        _ = C4 * (2 : ℝ) ^ (3 * m * d * q) * (1 / (2 : ℝ) ^ (2 * ω * q)) := by
            rw [hzn_ω]; simp only [C4]; ring
    have hexp_gap : 3 * m * d + 1 ≤ 2 * ω := by
      have hN_eq : N = 4 * d ^ 2 + 4 * d := by
        have h1 : (m + 1) ^ 2 = 4 * d ^ 2 + 4 * d + 1 := by
          simp only [m]; ring
        omega
      have h3md : 3 * m * d = 6 * d ^ 2 := by
        simp only [m]; ring
      nlinarith
    have h2_gap : (2 : ℝ) ^ (2 * ω * q) =
        (2 : ℝ) ^ (3 * m * d * q) * (2 : ℝ) ^ ((2 * ω - 3 * m * d) * q) := by
      rw [← pow_add, ← add_mul, Nat.add_sub_of_le (by omega)]
    have hmul_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * ω * q) := by positivity
    have h3_le : (2 : ℝ) ^ ((2 * ω - 3 * m * d) * q) ≤ C4 := by
      have hstep := mul_le_mul_of_nonneg_right h2_le hmul_pos.le
      have hcancel : C4 * (2 : ℝ) ^ (3 * m * d * q) * (1 / (2 : ℝ) ^ (2 * ω * q)) *
          (2 : ℝ) ^ (2 * ω * q) = C4 * (2 : ℝ) ^ (3 * m * d * q) := by
        rw [mul_assoc (C4 * (2 : ℝ) ^ (3 * m * d * q)), one_div_mul_cancel hmul_pos.ne', mul_one]
      rw [one_mul, hcancel, h2_gap] at hstep
      have hpos3 : (0 : ℝ) < (2 : ℝ) ^ (3 * m * d * q) := by positivity
      nlinarith
    have hq_le : q ≤ (2 * ω - 3 * m * d) * q := by
      have : 1 ≤ 2 * ω - 3 * m * d := by omega
      exact Nat.le_mul_of_pos_left q (by omega)
    exact (pow_le_pow_right₀ (by norm_num) hq_le).trans h3_le
  -- Contradiction for large `n`
  set n_big : ℕ := max N0 (Nat.ceil C4 + 2)
  have hcontra := hmain_bound n_big (le_max_left _ _)
  have hlt1 : C4 < (n_big - 1 : ℕ) := by
    have h1 : C4 ≤ (Nat.ceil C4 : ℝ) := Nat.le_ceil C4
    have h2 : Nat.ceil C4 < n_big - 1 := by omega
    exact lt_of_le_of_lt h1 (Nat.cast_lt.mpr h2)
  have hlt2 : (n_big - 1 : ℕ) < 2 ^ (2 ^ (n_big - 1)) := by
    have h1 : n_big - 1 < 2 ^ (n_big - 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (n_big - 1) < 2 ^ (2 ^ (n_big - 1)) := Nat.lt_two_pow_self
    omega
  have hlt3 : ((n_big - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (2 ^ (n_big - 1)) := by
    exact_mod_cast hlt2
  linarith

end A275975Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a275975.main :=
  A275975Proof.main_proof
