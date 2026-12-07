import OMAStatements.S_mo_265041
import Mathlib

namespace R265041

open OMA.S_mo_265041

lemma grid_zero (Q : ℕ → ℝ →₀ ℝ) (y : ℝ) (n : ℕ) :
    grid Q n 0 (fun _ => y) = (Q 0 y) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [grid, zero_add, Finset.sum_range_one, Nat.sub_zero]
    rw [ih, pow_succ, mul_comm]
    rfl

lemma grid_step (Q : ℕ → ℝ →₀ ℝ) (y : ℝ) (i : ℕ) (hi : 1 ≤ i)
    (hmid : ∀ k, 0 < k → k < i → delta Q k y = 0) (n : ℕ) :
    grid Q (n + 1) i (fun _ => y) =
      Q 0 y * grid Q n i (fun _ => y) + delta Q i y * (Q 0 y) ^ n := by
  simp only [grid]
  rw [Finset.sum_eq_add_of_mem 0 i (by simp) (by simp) (by omega)]
  · simp only [Nat.sub_zero, Nat.sub_self, grid_zero]
    rfl
  · intro k hk hne
    rw [hmid k (by omega) (by simp at hk; omega), zero_mul]

lemma grid_formula (Q : ℕ → ℝ →₀ ℝ) (y : ℝ) (i : ℕ) (hi : 1 ≤ i)
    (hmid : ∀ k, 0 < k → k < i → delta Q k y = 0) (n : ℕ) :
    grid Q (n + 1) i (fun _ => y) =
      (Q 0 y) ^ (n + 1) + ((n : ℝ) + 1) * delta Q i y * (Q 0 y) ^ n := by
  induction n with
  | zero =>
    rw [grid_step Q y i hi hmid 0]
    have : grid Q 0 i (fun _ => y) = 1 := rfl
    rw [this]
    simp
  | succ n ih =>
    rw [grid_step Q y i hi hmid (n + 1), ih]
    push_cast
    ring

lemma grid_one (Q : ℕ → ℝ →₀ ℝ) (x : Fin 1 → ℝ) (m : ℕ) : grid Q 1 m x = Q m (x 0) := by
  have h : grid Q 1 m x = ∑ k ∈ Finset.range (m + 1), delta Q k (x 0) := by
    simp only [grid]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    exact mul_one _
  rw [h]
  clear h
  induction m with
  | zero => simp; rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    show Q m (x 0) + (Q (m + 1) (x 0) - Q m (x 0)) = Q (m + 1) (x 0)
    ring

end R265041

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_265041.main := by
  intro μ _ Q hnull hint hex0 hexd
  have hsum1 : ∀ i, ∑ x ∈ (Q i).support, Q i x = 1 := by
    intro i
    have h := hex0 i 1 (by simp)
    simp only [Polynomial.eval_one, mul_one] at h
    rw [integral_const, smul_eq_mul, mul_one] at h
    simp only [probReal_univ] at h
    exact h
  have hex : ∃ i, Q i ≠ Q 0 := by
    by_contra hcon
    push Not at hcon
    let S := (Q 0).support
    let p : Polynomial ℝ := ∏ s ∈ S, (Polynomial.X - Polynomial.C s) ^ 2
    have hev : ∀ x, p.eval x = ∏ s ∈ S, (x - s) ^ 2 := by
      intro x
      simp only [p, Polynomial.eval_prod, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    obtain ⟨i, hi⟩ := hexd p.natDegree
    have h1 := hi p le_rfl
    rw [hcon i] at h1
    have hzero : (Q 0).sum (fun x w => w * p.eval x) = 0 := by
      unfold Finsupp.sum
      apply Finset.sum_eq_zero
      intro x hx
      show (Q 0 x) * p.eval x = 0
      rw [hev, Finset.prod_eq_zero hx (by ring), mul_zero]
    have hpos : 0 < ∫ x, p.eval x ∂μ := by
      have hnn : 0 ≤ fun x => p.eval x := fun x => by
        show (0:ℝ) ≤ p.eval x
        rw [hev]; exact Finset.prod_nonneg (fun s _ => sq_nonneg _)
      rw [integral_pos_iff_support_of_nonneg hnn (hint p)]
      have hc : μ ((↑S : Set ℝ)ᶜ) = 1 := (prob_compl_eq_one_iff S.measurableSet).2 (hnull S)
      have hsub : (↑S : Set ℝ)ᶜ ⊆ Function.support (fun x => p.eval x) := by
        intro x hx
        rw [Function.mem_support, hev, Finset.prod_ne_zero_iff]
        intro s hs
        exact pow_ne_zero _ (sub_ne_zero.2 (fun h => hx (by rw [Finset.mem_coe, h]; exact hs)))
      calc (0 : ENNReal) < 1 := one_pos
        _ = μ ((↑S : Set ℝ)ᶜ) := hc.symm
        _ ≤ _ := measure_mono hsub
    rw [hzero] at h1
    linarith
  classical
  let i := Nat.find hex
  have hi : Q i ≠ Q 0 := Nat.find_spec hex
  have hmin : ∀ k < i, Q k = Q 0 := by
    intro k hk
    have := Nat.find_min hex hk
    push Not at this
    exact this
  have hi1 : 1 ≤ i := by
    by_contra h0
    have : i = 0 := by omega
    exact hi (by rw [this])
  obtain ⟨j, hj⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hmid : ∀ y, ∀ k, 0 < k → k < i → OMA.S_mo_265041.delta Q k y = 0 := by
    intro y k hk0 hki
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show Q (k' + 1) y - Q k' y = 0
    rw [hmin _ hki, hmin k' (by omega), sub_self]
  have hdel : ∀ y, OMA.S_mo_265041.delta Q i y = Q i y - Q 0 y := by
    intro y
    rw [hj]
    show Q (j + 1) y - Q j y = _
    rw [← hj, hmin j (by omega)]
  -- a point where Q i - Q 0 is negative
  obtain ⟨y, hy⟩ : ∃ y, Q i y - Q 0 y < 0 := by
    by_contra hall
    push Not at hall
    apply hi
    let D := Q i - Q 0
    have hDsum : ∑ x ∈ D.support, D x = 0 := by
      have e := Finsupp.sum_sub_index (f := Q i) (g := Q 0) (h := fun _ w => w)
        (fun _ _ _ => rfl)
      unfold Finsupp.sum at e
      rw [e, hsum1, hsum1, sub_self]
    have hD0 : ∀ x ∈ D.support, D x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by
        show 0 ≤ Q i x - Q 0 x
        exact hall x)).1 hDsum
    ext x
    by_cases hx : x ∈ D.support
    · have := hD0 x hx
      have h2 : D x = Q i x - Q 0 x := rfl
      linarith
    · rw [Finsupp.notMem_support_iff] at hx
      have h2 : D x = Q i x - Q 0 x := rfl
      linarith
  have he : OMA.S_mo_265041.delta Q i y < 0 := by rw [hdel]; exact hy
  rcases lt_trichotomy (Q 0 y) 0 with hc | hc | hc
  · refine ⟨1, 0, fun _ => y, ?_⟩
    rw [R265041.grid_one]
    exact hc
  · -- Q 0 y = 0: pick z with Q 0 z > 0
    obtain ⟨z, hz⟩ : ∃ z, 0 < Q 0 z := by
      by_contra hall
      push Not at hall
      have := hsum1 0
      have : ∑ x ∈ (Q 0).support, Q 0 x ≤ 0 := Finset.sum_nonpos (fun x _ => hall x)
      linarith
    refine ⟨2, i, ![z, y], ?_⟩
    have hg : OMA.S_mo_265041.grid Q 2 i ![z, y] =
        ∑ k ∈ Finset.range (i + 1), OMA.S_mo_265041.delta Q k z * Q (i - k) y := by
      simp only [OMA.S_mo_265041.grid]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1
      have := R265041.grid_one Q (fun j => ![z, y] j.succ) (i - k)
      simp only [OMA.S_mo_265041.grid] at this ⊢
      exact this
    rw [hg, Finset.sum_eq_add_of_mem 0 i (by simp) (by simp) (by omega)]
    · rw [Nat.sub_zero, Nat.sub_self, hc, mul_zero, add_zero]
      show Q 0 z * Q i y < 0
      have : Q i y < 0 := by linarith
      exact mul_neg_of_pos_of_neg hz this
    · intro k hk hne
      rw [hmid z k (by omega) (by simp at hk; omega), zero_mul]
  · obtain ⟨n, hn⟩ := exists_nat_gt (Q 0 y / (-(OMA.S_mo_265041.delta Q i y)))
    have hn' : Q 0 y < n * (-(OMA.S_mo_265041.delta Q i y)) := by
      rwa [div_lt_iff₀ (by linarith)] at hn
    refine ⟨n + 1, i, fun _ => y, ?_⟩
    rw [R265041.grid_formula Q y i hi1 (hmid y) n]
    have hcn : 0 < (Q 0 y) ^ n := pow_pos hc n
    have hneg : Q 0 y + ((n : ℝ) + 1) * OMA.S_mo_265041.delta Q i y < 0 := by nlinarith
    calc (Q 0 y) ^ (n + 1) + ((n : ℝ) + 1) * OMA.S_mo_265041.delta Q i y * (Q 0 y) ^ n
        = (Q 0 y) ^ n * (Q 0 y + ((n : ℝ) + 1) * OMA.S_mo_265041.delta Q i y) := by ring
      _ < 0 := mul_neg_of_pos_of_neg hcn hneg
