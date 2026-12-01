import OMAStatements.S_mo_445289
import Mathlib

open OMA.S_mo_445289 Filter

namespace OMA.P_mo_445289

private noncomputable def A {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q))

private lemma A_zero {q : ℕ} (χ : DirichletCharacter ℂ q) : A χ 0 = 0 := by
  simp [A]

private lemma A_succ {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    A χ (n + 1) = A χ n + (-1 : ℂ) ^ n * starRingEnd ℂ (χ ((n + 1 : ℕ) : ZMod q)) := by
  unfold A
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp)]
  simp [add_comm]

private lemma M_succ {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    M (n + 1) χ = M n χ + (ArithmeticFunction.moebius (n + 1) : ℂ) * χ ((n + 1 : ℕ) : ZMod q) := by
  unfold M
  have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [h, Finset.sum_insert (by simp)]
  ring

private lemma norm_moebius_le_one (j : ℕ) : ‖(ArithmeticFunction.moebius j : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or j with h | h | h <;> simp [h]

private lemma norm_M_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖M n χ‖ ≤ (n : ℝ) := by
  unfold M
  calc
    ‖∑ j ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius j : ℂ) * χ (j : ZMod q)‖
      ≤ ∑ j ∈ Finset.Icc 1 n, ‖(ArithmeticFunction.moebius j : ℂ) * χ (j : ZMod q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        rw [norm_mul]
        calc
          ‖(ArithmeticFunction.moebius j : ℂ)‖ * ‖χ (j : ZMod q)‖
            ≤ 1 * 1 := by
              gcongr
              · exact norm_moebius_le_one j
              · exact χ.norm_le_one (j : ZMod q)
          _ = 1 := one_mul 1
    _ = (n : ℝ) := by simp

private lemma norm_A_le_self {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖A χ n‖ ≤ (n : ℝ) := by
  unfold A
  calc
    ‖∑ m ∈ Finset.Icc 1 n, (-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q))‖
      ≤ ∑ m ∈ Finset.Icc 1 n, ‖(-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro m _
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_conj]
        exact χ.norm_le_one (m : ZMod q)
    _ = (n : ℝ) := by simp

private lemma sum_Icc_split (g : ℕ → ℂ) (a b c : ℕ) (hab : a ≤ b + 1) (hbc : b ≤ c) :
    ∑ m ∈ Finset.Icc a c, g m =
      (∑ m ∈ Finset.Icc a b, g m) + ∑ m ∈ Finset.Icc (b + 1) c, g m := by
  have hdisj : Disjoint (Finset.Icc a b) (Finset.Icc (b + 1) c) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc a b ∪ Finset.Icc (b + 1) c = Finset.Icc a c := by
    ext x
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj]

private lemma A_add_two_mul_of_odd {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : Odd q) (n : ℕ) :
    A χ (n + 2 * q) = A χ n := by
  unfold A
  rw [sum_Icc_split _ 1 n (n + 2 * q) (by omega) (by omega)]
  have hzero :
      ∑ m ∈ Finset.Icc (n + 1) (n + 2 * q),
        (-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q)) = 0 := by
    rw [sum_Icc_split _ (n + 1) (n + q) (n + 2 * q) (by omega) (by omega)]
    have hshift :
        ∑ m ∈ Finset.Icc (n + q + 1) (n + 2 * q),
          (-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q)) =
        ∑ m ∈ Finset.Icc (n + 1) (n + q),
          -((-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q))) := by
      symm
      refine Finset.sum_nbij (fun m => m + q) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro m₁ _ m₂ _ h
        dsimp at h
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨m - q, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hsub : m + q - 1 = (m - 1) + q := by omega
        rw [hsub, pow_add, hq.neg_one_pow]
        have hcast : ((m + q : ℕ) : ZMod q) = (m : ZMod q) := by
          simp
        rw [hcast]
        ring
    rw [hshift, Finset.sum_neg_distrib, add_neg_cancel]
  rw [hzero, add_zero]

private lemma A_add_of_even_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : Even q) (n : ℕ) :
    A χ (n + q) = A χ n := by
  have hq_ne_one : q ≠ 1 := by
    rcases hq with ⟨k, rfl⟩
    omega
  have hχ_ne_one : χ ≠ 1 := by
    intro h
    have hc := hχ
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hc
    exact hq_ne_one hc.symm
  have hsum_zero : ∑ a : ZMod q, starRingEnd ℂ (χ a) = 0 := by
    rw [← map_sum, MulChar.sum_eq_zero_of_ne_one hχ_ne_one, map_zero]
  have hterm : ∀ m : ℕ, 1 ≤ m →
      (-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q)) = starRingEnd ℂ (χ (m : ZMod q)) := by
    intro m hm
    by_cases hm_odd : Odd m
    · rcases hm_odd with ⟨k, rfl⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub, pow_mul]
      norm_num
    · have hm_even : Even m := Nat.not_odd_iff_even.mp hm_odd
      have h2m : 2 ∣ m := even_iff_two_dvd.mp hm_even
      have h2q : 2 ∣ q := even_iff_two_dvd.mp hq
      have hnotcop : ¬ m.Coprime q := by
        intro hcop
        have h21 : 2 ∣ 1 := hcop ▸ Nat.dvd_gcd h2m h2q
        omega
      have hnotunit : ¬ IsUnit (m : ZMod q) := by
        rwa [ZMod.isUnit_iff_coprime]
      have hzero : χ (m : ZMod q) = 0 := (MulChar.apply_eq_zero_iff).mpr hnotunit
      simp [hzero]
  unfold A
  rw [sum_Icc_split _ 1 n (n + q) (by omega) (by omega)]
  have hblock :
      ∑ m ∈ Finset.Icc (n + 1) (n + q),
        (-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q)) = 0 := by
    have h1 :
        ∑ m ∈ Finset.Icc (n + 1) (n + q),
          (-1 : ℂ) ^ (m - 1) * starRingEnd ℂ (χ (m : ZMod q)) =
        ∑ m ∈ Finset.Icc (n + 1) (n + q), starRingEnd ℂ (χ (m : ZMod q)) := by
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Finset.mem_Icc] at hm
      exact hterm m (by omega)
    rw [h1]
    have h2 :
        ∑ m ∈ Finset.Icc (n + 1) (n + q), starRingEnd ℂ (χ (m : ZMod q)) =
        ∑ k ∈ Finset.range q, starRingEnd ℂ (χ ((n + 1 + k : ℕ) : ZMod q)) := by
      symm
      refine Finset.sum_nbij (fun k => n + 1 + k) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ h
        dsimp at h
        omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_Icc] at hm
        refine ⟨m - (n + 1), ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_range]
        omega
      · intro k _
        rfl
    rw [h2]
    have h3 :
        ∑ k ∈ Finset.range q, starRingEnd ℂ (χ ((n + 1 + k : ℕ) : ZMod q)) =
        ∑ a : Fin q, starRingEnd ℂ (χ (((n + 1 : ℕ) : ZMod q) + ((a : ℕ) : ZMod q))) := by
      rw [Finset.sum_fin_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_range] at hk
      simp [hk, Nat.cast_add]
    rw [h3]
    have h4 :
        ∑ a : Fin q, starRingEnd ℂ (χ (((n + 1 : ℕ) : ZMod q) + ((a : ℕ) : ZMod q))) =
        ∑ a : ZMod q, starRingEnd ℂ (χ (((n + 1 : ℕ) : ZMod q) + a)) := by
      have hq_pos : 0 < q := NeZero.pos q
      let e : Fin q ≃ ZMod q :=
        { toFun := fun a => (a : ZMod q)
          invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
          left_inv := fun a => by
            ext
            simp [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
          right_inv := fun z => by
            simp }
      exact Fintype.sum_equiv e _ _ (fun a => rfl)
    rw [h4]
    exact (Equiv.sum_comp (Equiv.addLeft (((n + 1 : ℕ) : ZMod q)))
      (fun a : ZMod q => starRingEnd ℂ (χ a))).trans hsum_zero
  rw [hblock, add_zero]

private lemma periodic_eq_mod {f : ℕ → ℂ} {p : ℕ} (hp : 0 < p) (hper : ∀ n, f (n + p) = f n) :
    ∀ n, f n = f (n % p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < p
    · rw [Nat.mod_eq_of_lt hlt]
    · have hge : p ≤ n := Nat.le_of_not_lt hlt
      have h1 : f n = f (n - p) := by
        have := hper (n - p)
        rwa [Nat.sub_add_cancel hge] at this
      have h2 : (n - p) % p = n % p := by
        have := Nat.add_mod_right (n - p) p
        rw [Nat.sub_add_cancel hge] at this
        exact this.symm
      rw [h1, ih (n - p) (by omega), h2]

private lemma norm_A_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (n : ℕ) :
    ‖A χ n‖ ≤ 2 * (q : ℝ) := by
  have hq_pos : 0 < q := NeZero.pos q
  rcases Nat.even_or_odd q with hq_even | hq_odd
  · rw [periodic_eq_mod hq_pos (A_add_of_even_primitive χ hχ hq_even) n]
    have hlt : n % q < q := Nat.mod_lt n hq_pos
    calc
      ‖A χ (n % q)‖ ≤ ((n % q : ℕ) : ℝ) := norm_A_le_self χ (n % q)
      _ ≤ (q : ℝ) := by exact_mod_cast hlt.le
      _ ≤ 2 * (q : ℝ) := by linarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]
  · have h2q_pos : 0 < 2 * q := by omega
    rw [periodic_eq_mod h2q_pos (A_add_two_mul_of_odd χ hq_odd) n]
    have hlt : n % (2 * q) < 2 * q := Nat.mod_lt n h2q_pos
    calc
      ‖A χ (n % (2 * q))‖ ≤ ((n % (2 * q) : ℕ) : ℝ) := norm_A_le_self χ (n % (2 * q))
      _ ≤ ((2 * q : ℕ) : ℝ) := by exact_mod_cast hlt.le
      _ = 2 * (q : ℝ) := by push_cast; ring

private lemma summation_by_parts {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        ((-1 : ℂ) ^ (n - 1) * starRingEnd ℂ (χ (n : ZMod q)) * M n χ) / (n : ℂ) =
      A χ N * (M N χ / (N : ℂ)) +
      ∑ n ∈ Finset.Icc 1 (N - 1),
        A χ n * (M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ)) := by
  induction N with
  | zero =>
    simp [A_zero]
  | succ k ih =>
    cases k with
    | zero =>
      simp [A_succ, A_zero]
    | succ m =>
      have hIcc1 : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hIcc2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc1, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      rw [hIcc2, Finset.sum_insert (by simp)]
      have hA : A χ (m + 2) =
          A χ (m + 1) + (-1 : ℂ) ^ (m + 1) * starRingEnd ℂ (χ ((m + 2 : ℕ) : ZMod q)) :=
        A_succ χ (m + 1)
      rw [hA]
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub]
      ring

private lemma norm_diff_M_div_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) (hn : 1 ≤ n) :
    ‖M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ)‖ ≤ 2 / ((n + 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + 1 ≠ 0)
  have hsplit :
      M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ) =
        M n χ / ((n : ℂ) * ((n + 1 : ℕ) : ℂ)) -
        ((ArithmeticFunction.moebius (n + 1) : ℂ) * χ ((n + 1 : ℕ) : ZMod q)) /
          ((n + 1 : ℕ) : ℂ) := by
    rw [M_succ]
    field_simp [hn_ne, hn1_ne]
    push_cast
    ring
  rw [hsplit]
  have h1 : ‖M n χ / ((n : ℂ) * ((n + 1 : ℕ) : ℂ))‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    calc
      ‖M n χ‖ / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))
        ≤ (n : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          gcongr
          exact norm_M_le χ n
      _ = 1 / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hn_pos.ne', hn1_pos.ne']
  have h2 :
      ‖((ArithmeticFunction.moebius (n + 1) : ℂ) * χ ((n + 1 : ℕ) : ZMod q)) /
          ((n + 1 : ℕ) : ℂ)‖ ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [norm_div, norm_mul, Complex.norm_natCast]
    have hnum : ‖(ArithmeticFunction.moebius (n + 1) : ℂ)‖ * ‖χ ((n + 1 : ℕ) : ZMod q)‖ ≤ 1 := by
      calc
        ‖(ArithmeticFunction.moebius (n + 1) : ℂ)‖ * ‖χ ((n + 1 : ℕ) : ZMod q)‖
          ≤ 1 * 1 := by
            gcongr
            · exact norm_moebius_le_one (n + 1)
            · exact χ.norm_le_one ((n + 1 : ℕ) : ZMod q)
        _ = 1 := one_mul 1
    gcongr
  calc
    ‖M n χ / ((n : ℂ) * ((n + 1 : ℕ) : ℂ)) -
        ((ArithmeticFunction.moebius (n + 1) : ℂ) * χ ((n + 1 : ℕ) : ZMod q)) /
          ((n + 1 : ℕ) : ℂ)‖
      ≤ ‖M n χ / ((n : ℂ) * ((n + 1 : ℕ) : ℂ))‖ +
        ‖((ArithmeticFunction.moebius (n + 1) : ℂ) * χ ((n + 1 : ℕ) : ZMod q)) /
          ((n + 1 : ℕ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ 1 / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := add_le_add h1 h2
    _ = 2 / ((n + 1 : ℕ) : ℝ) := by ring

private lemma norm_f_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {x : ℝ} (hx : 1 ≤ x) :
    ‖f x χ‖ ≤ 2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x) := by
  unfold f
  set N := ⌊x⌋₊
  have hN_pos : 1 ≤ N := Nat.le_floor (by simpa using hx)
  rw [summation_by_parts χ N]
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) := by positivity
  have hterm1 : ‖A χ N * (M N χ / (N : ℂ))‖ ≤ 2 * (q : ℝ) := by
    rw [norm_mul, norm_div, Complex.norm_natCast]
    have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hM : ‖M N χ‖ / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos_r]
      exact norm_M_le χ N
    calc
      ‖A χ N‖ * (‖M N χ‖ / (N : ℝ))
        ≤ (2 * (q : ℝ)) * 1 := by
          gcongr
          exact norm_A_le χ hχ N
      _ = 2 * (q : ℝ) := mul_one _
  have hsum_inv :
      ∑ n ∈ Finset.Icc 1 (N - 1), (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 1 + Real.log x := by
    have hshift :
        ∑ n ∈ Finset.Icc 1 (N - 1), (((n + 1 : ℕ) : ℝ)⁻¹) =
        ∑ k ∈ Finset.Icc 2 N, ((k : ℝ)⁻¹) := by
      refine Finset.sum_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        omega
      · intro n₁ _ n₂ _ h
        dsimp at h
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        refine ⟨k - 1, ?_, by dsimp; omega⟩
        simp only [Finset.mem_coe, Finset.mem_Icc]
        omega
      · intro n _
        rfl
    rw [hshift]
    have hsub : Finset.Icc 2 N ⊆ Finset.Icc 1 N := by
      intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    have hle_harm :
        ∑ k ∈ Finset.Icc 2 N, ((k : ℝ)⁻¹) ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro k _ _
      positivity
    have hharm_eq : ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    calc
      ∑ k ∈ Finset.Icc 2 N, ((k : ℝ)⁻¹)
        ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) := hle_harm
      _ = (harmonic N : ℝ) := hharm_eq
      _ ≤ 1 + Real.log x := harmonic_floor_le_one_add_log x hx
  have hterm2 :
      ‖∑ n ∈ Finset.Icc 1 (N - 1),
          A χ n * (M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ))‖ ≤
        4 * (q : ℝ) * (1 + Real.log x) := by
    calc
      ‖∑ n ∈ Finset.Icc 1 (N - 1),
          A χ n * (M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ))‖
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1),
            ‖A χ n * (M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1), (4 * (q : ℝ)) * (((n + 1 : ℕ) : ℝ)⁻¹) := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_Icc] at hn
          rw [norm_mul]
          calc
            ‖A χ n‖ * ‖M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ)‖
              ≤ (2 * (q : ℝ)) * (2 / ((n + 1 : ℕ) : ℝ)) := by
                gcongr
                · exact norm_A_le χ hχ n
                · exact norm_diff_M_div_le χ n hn.1
            _ = (4 * (q : ℝ)) * (((n + 1 : ℕ) : ℝ)⁻¹) := by ring
      _ = (4 * (q : ℝ)) * ∑ n ∈ Finset.Icc 1 (N - 1), (((n + 1 : ℕ) : ℝ)⁻¹) := by
          rw [← Finset.mul_sum]
      _ ≤ (4 * (q : ℝ)) * (1 + Real.log x) := by
          gcongr
  calc
    ‖A χ N * (M N χ / (N : ℂ)) +
        ∑ n ∈ Finset.Icc 1 (N - 1),
          A χ n * (M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ))‖
      ≤ ‖A χ N * (M N χ / (N : ℂ))‖ +
        ‖∑ n ∈ Finset.Icc 1 (N - 1),
          A χ n * (M n χ / (n : ℂ) - M (n + 1) χ / ((n + 1 : ℕ) : ℂ))‖ :=
        norm_add_le _ _
    _ ≤ 2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x) := add_le_add hterm1 hterm2

end OMA.P_mo_445289

theorem OMA.solution : type_of% @OMA.S_mo_445289.main := by
  intro q _ χ hχ ε hε0 hε1
  rintro ⟨c, hc, hΩ⟩
  set r : ℝ := (1 / 2 : ℝ) - ε
  have hr : 0 < r := by dsimp [r]; linarith
  have hlog_o : Real.log =o[atTop] (fun x : ℝ => x ^ r) := isLittleO_log_rpow_atTop hr
  have hconst_o : (fun _ : ℝ => (1 : ℝ)) =o[atTop] (fun x : ℝ => x ^ r) := by
    rw [Asymptotics.isLittleO_const_left]
    right
    exact tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hr)
  have hbound_o :
      (fun x : ℝ => 2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x)) =o[atTop]
        (fun x : ℝ => x ^ r) := by
    have h1 : (fun x : ℝ => 2 * (q : ℝ) * (1 : ℝ)) =o[atTop] (fun x : ℝ => x ^ r) :=
      hconst_o.const_mul_left (2 * (q : ℝ))
    have h2 : (fun x : ℝ => 4 * (q : ℝ) * (1 + Real.log x)) =o[atTop] (fun x : ℝ => x ^ r) :=
      (hconst_o.add hlog_o).const_mul_left (4 * (q : ℝ))
    simpa [mul_one] using h1.add h2
  have hev : ∀ᶠ x : ℝ in atTop,
      ‖2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x)‖ ≤ (c / 2) * ‖x ^ r‖ :=
    hbound_o.bound (by linarith : 0 < c / 2)
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨X₀, hX₀⟩
  rcases hΩ (max X₀ 1) with ⟨x, hx, hfx⟩
  have hx0 : X₀ ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxr_pos : 0 < x ^ r := Real.rpow_pos_of_pos (by linarith) r
  have h1 : ‖f x χ‖ ≤ 2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x) :=
    OMA.P_mo_445289.norm_f_le χ hχ hx1
  have h2 : ‖2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x)‖ ≤ (c / 2) * ‖x ^ r‖ := hX₀ x hx0
  have h3 : 2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x) ≤ (c / 2) * x ^ r := by
    have h4 : 2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x) ≤
        ‖2 * (q : ℝ) + 4 * (q : ℝ) * (1 + Real.log x)‖ := le_abs_self _
    have h5 : ‖x ^ r‖ = x ^ r := Real.norm_of_nonneg hxr_pos.le
    rw [h5] at h2
    linarith
  nlinarith
