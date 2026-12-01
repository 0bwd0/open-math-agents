import OMAStatements.S_mo_410490
import Mathlib

open OMA.S_mo_410490

private lemma coeff_expSeries_pow {F : Type*} [Field F] [Fintype F]
    (c : ℕ → RatFunc F) (n : ℕ) :
    PowerSeries.coeff ((Fintype.card F) ^ n) (expSeries c) = c n := by
  classical
  unfold expSeries
  rw [PowerSeries.coeff_mk]
  have hex : ∃ m : ℕ, (Fintype.card F) ^ n = (Fintype.card F) ^ m := ⟨n, rfl⟩
  rw [dif_pos hex]
  have hspec := Classical.choose_spec hex
  have hinj : Function.Injective (fun m : ℕ => (Fintype.card F) ^ m) :=
    Nat.pow_right_injective (Fintype.one_lt_card (α := F))
  exact congrArg c (hinj hspec.symm)

private lemma coeff_expSeries_of_not_pow {F : Type*} [Field F] [Fintype F]
    (c : ℕ → RatFunc F) {k : ℕ} (hk : ¬ ∃ n : ℕ, k = (Fintype.card F) ^ n) :
    PowerSeries.coeff k (expSeries c) = 0 := by
  classical
  unfold expSeries
  rw [PowerSeries.coeff_mk, dif_neg hk]

private lemma coeff_pow_eq_of_coeff_eq {R : Type*} [CommRing R] {N : ℕ}
    {f g : PowerSeries R} (h : ∀ i < N, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ n : ℕ, ∀ i < N, PowerSeries.coeff i (f ^ n) = PowerSeries.coeff i (g ^ n)
  | 0, _, _ => by simp
  | n + 1, i, hi => by
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = i := by simpa using hx
    rw [coeff_pow_eq_of_coeff_eq h n x.1 (by omega), h x.2 (by omega)]

private lemma coeff_pow_prime_pow {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (f : PowerSeries R) (m k : ℕ) :
    PowerSeries.coeff k (f ^ (p ^ m)) =
      if p ^ m ∣ k then (PowerSeries.coeff (k / p ^ m) f) ^ (p ^ m) else 0 := by
  have : CharP (PowerSeries R) p :=
    charP_of_injective_ringHom (f := PowerSeries.C (R := R)) PowerSeries.C_injective p
  let g : PowerSeries R :=
    ∑ j ∈ Finset.range (k + 1), PowerSeries.C (PowerSeries.coeff j f) * PowerSeries.X ^ j
  have hfg : ∀ i < k + 1, PowerSeries.coeff i f = PowerSeries.coeff i g := by
    intro i hi
    simp only [g, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [Ne.symm hbi]
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'
  rw [coeff_pow_eq_of_coeff_eq hfg (p ^ m) k (Nat.lt_succ_self k)]
  have hgpow :
      g ^ (p ^ m) =
        ∑ j ∈ Finset.range (k + 1),
          PowerSeries.C ((PowerSeries.coeff j f) ^ (p ^ m)) * PowerSeries.X ^ (j * p ^ m) := by
    dsimp [g]
    rw [sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hgpow, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  have hpm_pos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  by_cases hd : p ^ m ∣ k
  · rw [if_pos hd]
    have hdiv_lt : k / p ^ m < k + 1 := Nat.lt_succ_of_le (Nat.div_le_self k (p ^ m))
    rw [Finset.sum_eq_single (k / p ^ m)]
    · rw [if_pos (Nat.div_mul_cancel hd).symm]
    · intro b _ hb
      rw [if_neg]
      intro hbk
      apply hb
      rw [hbk, Nat.mul_div_cancel _ hpm_pos]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hdiv_lt) hmem
  · rw [if_neg hd]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro hbk
    exact hd ⟨b, by rw [hbk, mul_comm]⟩

private lemma coeff_expSeries_pow_card_pow {F : Type*} [Field F] [Fintype F]
    (c : ℕ → RatFunc F) (d k : ℕ) :
    PowerSeries.coeff k ((expSeries c) ^ ((Fintype.card F) ^ d)) =
      if (Fintype.card F) ^ d ∣ k then
        (PowerSeries.coeff (k / (Fintype.card F) ^ d) (expSeries c)) ^ ((Fintype.card F) ^ d)
      else 0 := by
  obtain ⟨p, e, hp, _, hpe⟩ := FiniteField.isPrimePow_card (K := F)
  have : Fact p.Prime := ⟨hp.nat_prime⟩
  have hcard : Fintype.card F = p ^ e := hpe.symm
  have : CharP F p := charP_of_card_eq_prime_pow hcard
  have : CharP (RatFunc F) p :=
    charP_of_injective_ringHom (f := algebraMap F (RatFunc F)) (algebraMap F (RatFunc F)).injective p
  have hpow : (Fintype.card F) ^ d = p ^ (e * d) := by rw [hcard, ← pow_mul]
  rw [hpow]
  exact coeff_pow_prime_pow (expSeries c) (e * d) k

private lemma ratFunc_X_pow_sub_X_ne_zero {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 0 < n) :
    (RatFunc.X : RatFunc F) ^ ((Fintype.card F) ^ n) - RatFunc.X ≠ 0 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqn : 1 < (Fintype.card F) ^ n := one_lt_pow₀ hq (Nat.ne_of_gt hn)
  have hpoly : (Polynomial.X : Polynomial F) ^ ((Fintype.card F) ^ n) - Polynomial.X ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial F => p.coeff ((Fintype.card F) ^ n)) h0
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_zero, ↓reduceIte, if_neg (Nat.ne_of_lt hqn), sub_zero] at hc
    exact one_ne_zero hc
  intro h0
  apply hpoly
  apply RatFunc.algebraMap_injective F
  rw [map_sub, map_pow, RatFunc.algebraMap_X, map_zero]
  exact h0

private noncomputable def witnessC (F : Type*) [Field F] [Fintype F] : ℕ → RatFunc F
  | 0 => 1
  | 1 => 0
  | n + 2 =>
    (witnessC F n) ^ ((Fintype.card F) ^ 2) /
      ((RatFunc.X : RatFunc F) ^ ((Fintype.card F) ^ (n + 2)) - RatFunc.X)

private lemma witnessC_odd (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    witnessC F (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hq2 : (Fintype.card F) ^ 2 ≠ 0 := pow_ne_zero 2 Fintype.card_ne_zero
    change (witnessC F (2 * k + 1)) ^ ((Fintype.card F) ^ 2) / _ = 0
    rw [ih, zero_pow hq2, zero_div]

private lemma isDrinfeldExp_iff_two {F : Type*} [Field F] [Fintype F]
    (c : ℕ → RatFunc F) :
    IsDrinfeldExp (![(0 : Polynomial F), 1]) c ↔
      c 0 = 1 ∧
      c 1 = 0 ∧
      ∀ n : ℕ, c (n + 2) =
        (c n) ^ ((Fintype.card F) ^ 2) /
          ((RatFunc.X : RatFunc F) ^ ((Fintype.card F) ^ (n + 2)) - RatFunc.X) := by
  set q := Fintype.card F with hq_def
  have hq : 1 < q := Fintype.one_lt_card
  have hq_pos : 0 < q := by omega
  have hq2_pos : 0 < q ^ 2 := pow_pos hq_pos 2
  have hsum :
      (∑ i : Fin 2,
          PowerSeries.C (algebraMap (Polynomial F) (RatFunc F) ((![(0 : Polynomial F), 1]) i)) *
            (expSeries c) ^ (q ^ (i.1 + 1))) =
        (expSeries c) ^ (q ^ 2) := by
    rw [Fin.sum_univ_two]
    simp
  constructor
  · rintro ⟨hc0, heq⟩
    rw [hsum] at heq
    refine ⟨hc0, ?_, ?_⟩
    · have h1 := congrArg (PowerSeries.coeff (q ^ 1)) heq
      rw [PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_C_mul,
        coeff_expSeries_pow, coeff_expSeries_pow_card_pow] at h1
      have hndvd : ¬ q ^ 2 ∣ q ^ 1 := by
        intro hdvd
        have hle := Nat.le_of_dvd (pow_pos hq_pos 1) hdvd
        have hlt : q ^ 1 < q ^ 2 := Nat.pow_lt_pow_right hq (by omega)
        omega
      rw [if_neg hndvd, add_zero] at h1
      have hsub : ((RatFunc.X : RatFunc F) ^ (q ^ 1) - RatFunc.X) * c 1 = 0 := by
        linear_combination h1
      rcases mul_eq_zero.mp hsub with hX | hc1
      · exact absurd hX (ratFunc_X_pow_sub_X_ne_zero (F := F) (by omega))
      · exact hc1
    · intro n
      have h2 := congrArg (PowerSeries.coeff (q ^ (n + 2))) heq
      rw [PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_C_mul,
        coeff_expSeries_pow, coeff_expSeries_pow_card_pow] at h2
      have hdvd : q ^ 2 ∣ q ^ (n + 2) := by
        refine ⟨q ^ n, ?_⟩
        rw [← pow_add, add_comm]
      have hdiv : q ^ (n + 2) / q ^ 2 = q ^ n := by
        rw [show q ^ (n + 2) = q ^ n * q ^ 2 by rw [← pow_add], Nat.mul_div_cancel _ hq2_pos]
      rw [if_pos hdvd, hdiv, coeff_expSeries_pow] at h2
      have hsub :
          ((RatFunc.X : RatFunc F) ^ (q ^ (n + 2)) - RatFunc.X) * c (n + 2) =
            (c n) ^ (q ^ 2) := by
        linear_combination h2
      have hne := ratFunc_X_pow_sub_X_ne_zero (F := F) (n := n + 2) (by omega)
      exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hsub)
  · rintro ⟨hc0, hc1, hrec⟩
    refine ⟨hc0, ?_⟩
    rw [hsum]
    ext k
    rw [PowerSeries.coeff_rescale, map_add, PowerSeries.coeff_C_mul,
      coeff_expSeries_pow_card_pow]
    by_cases hex : ∃ n : ℕ, k = q ^ n
    · rcases hex with ⟨n, rfl⟩
      rw [coeff_expSeries_pow]
      cases n with
      | zero =>
        have hndvd : ¬ q ^ 2 ∣ q ^ 0 := by
          intro hdvd
          have hle := Nat.le_of_dvd (by simp) hdvd
          have hlt : q ^ 0 < q ^ 2 := Nat.pow_lt_pow_right hq (by omega)
          omega
        rw [if_neg hndvd, add_zero, pow_zero, pow_one]
      | succ n =>
        cases n with
        | zero =>
          have hndvd : ¬ q ^ 2 ∣ q ^ 1 := by
            intro hdvd
            have hle := Nat.le_of_dvd (pow_pos hq_pos 1) hdvd
            have hlt : q ^ 1 < q ^ 2 := Nat.pow_lt_pow_right hq (by omega)
            omega
          rw [if_neg hndvd, hc1, mul_zero, mul_zero, add_zero]
        | succ m =>
          have hdvd : q ^ 2 ∣ q ^ (m + 2) := by
            refine ⟨q ^ m, ?_⟩
            rw [← pow_add, add_comm]
          have hdiv : q ^ (m + 2) / q ^ 2 = q ^ m := by
            rw [show q ^ (m + 2) = q ^ m * q ^ 2 by rw [← pow_add], Nat.mul_div_cancel _ hq2_pos]
          rw [if_pos hdvd, hdiv, coeff_expSeries_pow, hrec m, ← hq_def]
          have hne : (RatFunc.X : RatFunc F) ^ (q ^ (m + 2)) - RatFunc.X ≠ 0 :=
            ratFunc_X_pow_sub_X_ne_zero (F := F) (n := m + 2) (by omega)
          field_simp [hne]
          ring
    · rw [coeff_expSeries_of_not_pow c hex, mul_zero, mul_zero, zero_add]
      split_ifs with hdvd
      · have hnot : ¬ ∃ m : ℕ, k / q ^ 2 = q ^ m := by
          rintro ⟨m, hm⟩
          apply hex
          refine ⟨m + 2, ?_⟩
          rw [pow_add, ← hm, Nat.div_mul_cancel hdvd]
        rw [coeff_expSeries_of_not_pow c hnot, zero_pow (Nat.ne_of_gt hq2_pos)]
      · rfl

theorem OMA.solution : type_of% @OMA.S_mo_410490.main := by
  intro F _ _
  refine ⟨2, by omega, ![(0 : Polynomial F), 1], ?_, ?_, ?_⟩
  · simp
  · refine ⟨witnessC F, ?_, ?_⟩
    · dsimp only
      rw [isDrinfeldExp_iff_two]
      exact ⟨rfl, rfl, fun _ => rfl⟩
    · intro c hc
      rw [isDrinfeldExp_iff_two] at hc
      rcases hc with ⟨hc0, hc1, hrec⟩
      funext n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        match n with
        | 0 => exact hc0
        | 1 => exact hc1
        | m + 2 =>
          rw [hrec m, ih m (by omega)]
          rfl
  · intro c hc
    have hEq : c = witnessC F := by
      rw [isDrinfeldExp_iff_two] at hc
      rcases hc with ⟨hc0, hc1, hrec⟩
      funext n
      induction n using Nat.strongRecOn with
      | _ n ih =>
        match n with
        | 0 => exact hc0
        | 1 => exact hc1
        | m + 2 =>
          rw [hrec m, ih m (by omega)]
          rfl
    rw [hEq]
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 2 * k + 1) ?_ ?_
    · intro a b hab
      dsimp only at hab
      omega
    · intro k
      exact witnessC_odd F k
