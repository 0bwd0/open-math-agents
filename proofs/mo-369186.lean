import OMAStatements.S_mo_369186
import Mathlib

namespace OMA.W286b

open Polynomial IsUltrametricDist

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma sum_lt_one {ι : Type*} (t : Finset ι) (f : ι → K) (h : ∀ i ∈ t, ‖f i‖ < 1) :
    ‖∑ i ∈ t, f i‖ < 1 := by
  rcases t.eq_empty_or_nonempty with ht | ht
  · subst ht; simp
  · obtain ⟨i, hi, hle⟩ := exists_norm_finsetSum_le_of_nonempty ht f
    exact lt_of_le_of_lt hle (h i hi)

lemma norm_mprod (s : Multiset K) : ‖s.prod‖ = (s.map (fun x => ‖x‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [norm_mul, ih]

lemma pow_card_le (s : Multiset ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ x ∈ s, a ≤ x) :
    a ^ Multiset.card s ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.card_cons, pow_succ, Multiset.prod_cons, mul_comm]
    have hb := h b (Multiset.mem_cons_self b s)
    exact mul_le_mul hb (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx)))
      (pow_nonneg ha _) (le_trans ha hb)

def Sm (S : K[X]) : Prop := S.coeff 0 = 1 ∧ ∀ j, 1 ≤ j → ‖S.coeff j‖ < 1

lemma Sm.le_one {S : K[X]} (h : Sm S) (j : ℕ) : ‖S.coeff j‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj; rw [h.1, norm_one]
  · exact le_of_lt (h.2 j hj)

lemma sm_mul {S T : K[X]} (hS : Sm S) (hT : Sm T) : Sm (S * T) := by
  refine ⟨by rw [mul_coeff_zero, hS.1, hT.1, mul_one], ?_⟩
  intro j hj
  rw [coeff_mul]
  apply sum_lt_one
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [norm_mul]
  rcases Nat.eq_zero_or_pos x.1 with h1 | h1
  · have h2 : 1 ≤ x.2 := by omega
    have := hT.2 _ h2
    have := hS.le_one x.1
    have := norm_nonneg (S.coeff x.1)
    nlinarith [norm_nonneg (T.coeff x.2)]
  · have := hS.2 _ h1
    have := hT.le_one x.2
    nlinarith [norm_nonneg (T.coeff x.2), norm_nonneg (S.coeff x.1)]

lemma sm_factor (a : K) (ha : ‖a‖ < 1) : Sm (1 - C a * X) := by
  refine ⟨by simp, ?_⟩
  intro j hj
  rw [coeff_sub, coeff_one, coeff_C_mul_X]
  rcases Nat.lt_or_ge j 2 with h | h
  · have : j = 1 := by omega
    subst this; simpa using ha
  · rw [if_neg (by omega), if_neg (by omega)]; simp

lemma sm_prod (s : Multiset K) (h : ∀ w ∈ s, 1 < ‖w‖) :
    Sm (s.map (fun w => 1 - C w⁻¹ * X)).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨by simp, fun j hj => by
      rw [Multiset.map_zero, Multiset.prod_zero, coeff_one, if_neg (by omega)]; simp⟩
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    apply sm_mul
    · apply sm_factor
      have := h a (Multiset.mem_cons_self a s)
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ this
    · exact ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))

lemma bd_prod (s : Multiset K) (h : ∀ w ∈ s, ‖w‖ ≤ 1) (j : ℕ) :
    ‖(s.map (fun w => X - C w)).prod.coeff j‖ ≤ 1 := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, coeff_mul]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro x _
    rw [norm_mul]
    have h1 : ‖(X - C a).coeff x.1‖ ≤ 1 := by
      rw [coeff_sub, coeff_X, coeff_C]
      have ha := h a (Multiset.mem_cons_self a s)
      rcases Nat.lt_or_ge x.1 2 with hx | hx
      · interval_cases hx' : x.1 <;> simp [ha]
      · rw [if_neg (by omega), if_neg (by omega)]; simp
    have h2 := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw)) x.2
    nlinarith [norm_nonneg ((X - C a).coeff x.1),
      norm_nonneg ((s.map (fun w => X - C w)).prod.coeff x.2)]

lemma split_factor (s : Multiset K) (h : ∀ w ∈ s, w ≠ 0) :
    (s.map (fun w => X - C w)).prod =
      C (s.map (fun w => -w)).prod * (s.map (fun w => 1 - C w⁻¹ * X)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, ih (fun w hw => h w (Multiset.mem_cons_of_mem hw)),
      Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, C_mul]
    have : X - C a = C (-a) * (1 - C a⁻¹ * X) := by
      rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ ha, C_neg, C_neg,
        C_1]; ring
    rw [this]; ring

lemma eval_sm (S : K[X]) (hS : Sm S) (z : K) (hz : ‖z‖ ≤ 1) : ‖S.eval z‖ = 1 := by
  rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, hS.1]
  have hr : ‖∑ i ∈ Finset.range S.natDegree, S.coeff (i + 1) * z ^ (i + 1)‖ < 1 := by
    apply sum_lt_one
    intro i _
    rw [norm_mul, norm_pow]
    have h1 := hS.2 (i+1) (by omega)
    have h2 : ‖z‖ ^ (i+1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
    nlinarith [pow_nonneg (norm_nonneg z) (i+1), norm_nonneg (S.coeff (i+1))]
  rw [norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact ne_of_lt hr), norm_one]
  exact max_eq_right (le_of_lt hr)

lemma key [IsAlgClosed K] (P : K[X]) (h0 : P.coeff 0 = 1) (hle : ∀ n, ‖P.coeff n‖ ≤ 1)
    (q : ℕ) (hq : ‖P.coeff q‖ = 1) (hlt : ∀ n, q < n → ‖P.coeff n‖ < 1) :
    ∃ U : Multiset K, Multiset.card U = q ∧ (∀ w ∈ U, ‖w‖ = 1) ∧
      ∀ z, ‖z‖ ≤ 1 → ‖P.eval z‖ = (U.map (fun w => ‖z - w‖)).prod := by
  have hP0 : P ≠ 0 := fun h => by rw [h, coeff_zero] at h0; exact zero_ne_one h0
  -- all roots have norm at least one
  have hroot : ∀ w ∈ P.roots, 1 ≤ ‖w‖ := by
    intro w hw
    by_contra hlt1
    rw [not_le] at hlt1
    have hev : P.eval w = 0 := (mem_roots hP0).1 hw
    rw [eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, h0] at hev
    have hr : ‖∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) * w ^ (i + 1)‖ < 1 := by
      apply sum_lt_one
      intro i _
      rw [norm_mul, norm_pow]
      have h1 := hle (i+1)
      have h2 : ‖w‖ ^ (i+1) < 1 := pow_lt_one₀ (norm_nonneg _) hlt1 (by omega)
      nlinarith [pow_nonneg (norm_nonneg w) (i+1), norm_nonneg (P.coeff (i+1))]
    have : ‖∑ i ∈ Finset.range P.natDegree, P.coeff (i + 1) * w ^ (i + 1) + 1‖ = 1 := by
      rw [add_comm, norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (ne_of_lt hr).symm),
        norm_one]
      exact max_eq_left (le_of_lt hr)
    rw [hev, norm_zero] at this
    exact zero_ne_one this
  set R := P.roots with hR
  set U := R.filter (fun w => ‖w‖ ≤ 1) with hU
  set V := R.filter (fun w => ¬ ‖w‖ ≤ 1) with hV
  have hUV : U + V = R := Multiset.filter_add_not _ R
  have hU1 : ∀ w ∈ U, ‖w‖ = 1 := by
    intro w hw
    rw [hU, Multiset.mem_filter] at hw
    exact le_antisymm hw.2 (hroot w hw.1)
  have hV1 : ∀ w ∈ V, 1 < ‖w‖ := by
    intro w hw
    rw [hV, Multiset.mem_filter] at hw
    exact lt_of_not_ge hw.2
  have hV0 : ∀ w ∈ V, w ≠ 0 := fun w hw h => by
    have := hV1 w hw; rw [h, norm_zero] at this; linarith
  set Q := (U.map (fun w => X - C w)).prod with hQ
  set S := (V.map (fun w => 1 - C w⁻¹ * X)).prod with hS
  set c := P.leadingCoeff * (V.map (fun w => -w)).prod with hc
  have hSm : Sm S := sm_prod V hV1
  have hPeq : P = C c * (Q * S) := by
    have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
    rw [← hR, ← hUV, Multiset.map_add, Multiset.prod_add, split_factor V hV0] at h1
    rw [← h1, hc, C_mul]; ring
  have hQeval : ∀ z, ‖Q.eval z‖ = (U.map (fun w => ‖z - w‖)).prod := by
    intro z
    rw [hQ, eval_multiset_prod, Multiset.map_map, norm_mprod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro w _
    simp
  have hQ0 : ‖Q.eval 0‖ = 1 := by
    rw [hQeval]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hx
    rw [zero_sub, norm_neg, hU1 w hw]
  have hc1 : ‖c‖ = 1 := by
    have h := congrArg (eval 0) hPeq
    rw [← coeff_zero_eq_eval_zero, h0, eval_mul, eval_C, eval_mul] at h
    have h2 := congrArg norm h
    rw [norm_one, norm_mul c, norm_mul (eval 0 Q), hQ0, eval_sm S hSm 0 (by simp)] at h2
    linarith
  refine ⟨U, ?_, hU1, ?_⟩
  · have hQmon : Q.Monic := monic_multiset_prod_of_monic _ _ (fun w _ => monic_X_sub_C w)
    have hQdeg : Q.natDegree = Multiset.card U := natDegree_multiset_prod_X_sub_C_eq_card U
    have hQb : ∀ j, ‖Q.coeff j‖ ≤ 1 := bd_prod U (fun w hw => le_of_eq (hU1 w hw))
    have hcoef : ∀ k, ‖P.coeff k‖ = ‖(Q * S).coeff k‖ := by
      intro k; rw [hPeq, coeff_C_mul, norm_mul, hc1, one_mul]
    set m := Multiset.card U with hm
    -- coefficient m has norm one
    have hm1 : ‖(Q * S).coeff m‖ = 1 := by
      rw [coeff_mul, ← Finset.add_sum_erase _ _ (show ((m, 0) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal m by simp)]
      have hlead : Q.coeff m * S.coeff 0 = 1 := by
        rw [hSm.1, mul_one, ← hQdeg]; exact hQmon
      have hr : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (m, 0), Q.coeff x.1 * S.coeff x.2‖ < 1 := by
        apply sum_lt_one
        intro x hx
        rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hx2 : 1 ≤ x.2 := by
          by_contra hh
          apply hx.1
          ext <;> simp <;> omega
        rw [norm_mul]
        have := hSm.2 _ hx2
        have := hQb x.1
        nlinarith [norm_nonneg (Q.coeff x.1), norm_nonneg (S.coeff x.2)]
      rw [hlead, norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact (ne_of_lt hr).symm),
        norm_one]
      exact max_eq_left (le_of_lt hr)
    have hmq : m ≤ q := by
      by_contra hh
      have := hlt m (by omega)
      rw [hcoef, hm1] at this
      exact lt_irrefl _ this
    by_contra hne
    have hmq' : m < q := lt_of_le_of_ne hmq hne
    have : ‖(Q * S).coeff q‖ < 1 := by
      rw [coeff_mul]
      apply sum_lt_one
      intro x hx
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases Nat.lt_or_ge m x.1 with h1 | h1
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, norm_zero]; exact zero_lt_one
      · rw [norm_mul]
        have := hSm.2 x.2 (by omega)
        have := hQb x.1
        nlinarith [norm_nonneg (Q.coeff x.1), norm_nonneg (S.coeff x.2)]
    rw [← hcoef, hq] at this
    exact lt_irrefl _ this
  · intro z hz
    rw [hPeq, eval_mul, eval_C, eval_mul, norm_mul c, norm_mul (eval z Q), hc1,
      eval_sm S hSm z hz, hQeval]
    ring

end OMA.W286b

namespace OMA.W286c

open Polynomial IsUltrametricDist OMA.W286b Filter Topology

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def PP (M : ℕ) : (PadicComplex p)[X] :=
  ∑ n ∈ Finset.range M, C ((n.factorial : ℕ) : PadicComplex p) * X ^ n

lemma coeffPP (M n : ℕ) : (PP p M).coeff n =
    if n < M then ((n.factorial : ℕ) : PadicComplex p) else 0 := by
  simp [PP, finsetSum_coeff, coeff_C_mul_X_pow]

lemma evalPP (M : ℕ) (z : PadicComplex p) :
    (PP p M).eval z = ∑ n ∈ Finset.range M, ((n.factorial : ℕ) : PadicComplex p) * z ^ n := by
  simp [PP, eval_finsetSum]

lemma normnat (n : ℕ) : ‖(n : PadicComplex p)‖ = ‖(n : ℚ_[p])‖ := by
  have := PadicComplex.norm_extends' (p := p) (n : ℚ_[p])
  simpa using this

lemma pdvd (k : ℕ) : p ^ k ∣ (p * k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, pow_succ]
    exact dvd_trans (mul_dvd_mul ih (Nat.dvd_factorial hp.out.pos le_rfl))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

lemma fact_bound (n : ℕ) : ‖((n.factorial : ℕ) : PadicComplex p)‖ ≤ (1 / (p:ℝ)) ^ (n / p) := by
  rw [normnat]
  have hd : p ^ (n / p) ∣ n.factorial :=
    dvd_trans (pdvd p (n / p)) (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
  have hd' : ((p ^ (n / p) : ℕ) : ℤ) ∣ ((n.factorial : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hd
  have := (Padic.norm_int_le_pow_iff_dvd (p := p) ((n.factorial : ℕ) : ℤ) (n / p)).2
    (by exact_mod_cast hd')
  rw [Int.cast_natCast] at this
  rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
  exact this

lemma fact_le_one (n : ℕ) : ‖((n.factorial : ℕ) : PadicComplex p)‖ ≤ 1 :=
  le_trans (fact_bound p n) (pow_le_one₀ (by positivity)
    (by rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)))

lemma fact_eq_one (n : ℕ) (hn : n < p) : ‖((n.factorial : ℕ) : PadicComplex p)‖ = 1 := by
  rw [normnat, Padic.norm_natCast_eq_one_iff]
  exact (Nat.Prime.coprime_iff_not_dvd hp.out).2 (fun h => by
    rw [hp.out.dvd_factorial] at h; omega)

lemma fact_lt_one (n : ℕ) (hn : p ≤ n) : ‖((n.factorial : ℕ) : PadicComplex p)‖ < 1 := by
  rw [normnat, Padic.norm_natCast_lt_one_iff]
  exact hp.out.dvd_factorial.2 hn

lemma keyPP (M : ℕ) (hM : p ≤ M) : ∃ U : Multiset (PadicComplex p), Multiset.card U = p - 1 ∧
    (∀ w ∈ U, ‖w‖ = 1) ∧
    ∀ z, ‖z‖ ≤ 1 → ‖(PP p M).eval z‖ = (U.map (fun w => ‖z - w‖)).prod := by
  have hp1 := hp.out.one_lt
  apply key
  · rw [coeffPP, if_pos (by omega)]; simp
  · intro n; rw [coeffPP]; split_ifs
    · exact fact_le_one p n
    · simp
  · rw [coeffPP, if_pos (by omega)]; exact fact_eq_one p _ (by omega)
  · intro n hn; rw [coeffPP]; split_ifs
    · exact fact_lt_one p n (by omega)
    · simp

lemma stepPP (M : ℕ) (hM : p ≤ M) (z : PadicComplex p) (hz : ‖z‖ ≤ 1) :
    ∃ w, ‖w‖ = 1 ∧ (PP p M).eval w = 0 ∧ ‖z - w‖ ^ (p - 1) ≤ ‖(PP p M).eval z‖ := by
  classical
  obtain ⟨U, hcard, hU1, hform⟩ := keyPP p M hM
  have hne : U.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h; rw [h, Multiset.card_zero] at hcard; have := hp.out.two_le; omega
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image U.toFinset (fun w => ‖z - w‖) hne
  rw [Multiset.mem_toFinset] at hw
  refine ⟨w, hU1 w hw, ?_, ?_⟩
  · have := hform w (le_of_eq (hU1 w hw))
    rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨w, hw, by simp⟩)] at this
    exact norm_eq_zero.1 this
  · rw [hform z hz, ← hcard, ← Multiset.card_map (fun w => ‖z - w‖) U]
    apply pow_card_le _ _ (norm_nonneg _)
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact hmin y (Multiset.mem_toFinset.2 hy)

lemma lip (M : ℕ) (a b : PadicComplex p) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ‖(PP p M).eval a - (PP p M).eval b‖ ≤ ‖a - b‖ := by
  rw [evalPP, evalPP, ← Finset.sum_sub_distrib]
  apply norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
  intro n _
  rw [← mul_sub, ← geom_sum₂_mul, norm_mul, norm_mul]
  have h1 := fact_le_one p n
  have h2 : ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖ ≤ 1 := by
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i _
    rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hb)
  have h3 := norm_nonneg (a - b)
  calc _ ≤ 1 * (1 * ‖a - b‖) := by gcongr
    _ = ‖a - b‖ := by ring

end OMA.W286c

open OMA.W286c OMA.W286b Polynomial IsUltrametricDist Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_369186.main := by
  intro p hp
  have hp1 := hp.out.one_lt
  have hp2 := hp.out.two_le
  have hstep' : ∀ k : ℕ, ∀ z : PadicComplex p, ∃ w : PadicComplex p, ‖z‖ ≤ 1 →
      (‖w‖ = 1 ∧ (PP p (p + k + 1)).eval w = 0 ∧
        ‖z - w‖ ^ (p - 1) ≤ ‖(PP p (p + k + 1)).eval z‖) := by
    intro k z
    by_cases hz : ‖z‖ ≤ 1
    · obtain ⟨w, h⟩ := stepPP p (p + k + 1) (by omega) z hz
      exact ⟨w, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose F hF using hstep'
  obtain ⟨w0, hw0, hw0r, -⟩ := stepPP p p le_rfl 0 (by simp)
  let zs : ℕ → PadicComplex p := fun k => Nat.rec w0 (fun k z => F k z) k
  have hzs : ∀ k, zs (k + 1) = F k (zs k) := fun k => rfl
  have hinv : ∀ k, ‖zs k‖ = 1 ∧ (PP p (p + k)).eval (zs k) = 0 := by
    intro k
    induction k with
    | zero => exact ⟨hw0, hw0r⟩
    | succ k ih =>
      rw [hzs]
      obtain ⟨h1, h2, -⟩ := hF k (zs k) (le_of_eq ih.1)
      exact ⟨h1, by rw [← add_assoc]; exact h2⟩
  set e : ℕ → ℕ := fun k => ((p + k) / p) / (p - 1) with he
  set γ : ℕ → ℝ := fun k => (1 / (p:ℝ)) ^ e k with hγ
  have hb0 : (0:ℝ) ≤ 1 / (p:ℝ) := by positivity
  have hb1 : 1 / (p:ℝ) ≤ 1 := by
    rw [one_div]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hp1.le)
  have hb1' : 1 / (p:ℝ) < 1 := by
    rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp1)
  have hγ0 : ∀ k, 0 ≤ γ k := fun k => pow_nonneg hb0 _
  have hγanti : Antitone γ := by
    intro a b hab
    apply pow_le_pow_of_le_one hb0 hb1
    exact Nat.div_le_div_right (Nat.div_le_div_right (by omega))
  have he_top : Tendsto e atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨p * (b * (p - 1)), fun k hk => ?_⟩
    have h1 : b * (p - 1) ≤ (p + k) / p := by
      rw [Nat.le_div_iff_mul_le hp.out.pos]
      nlinarith
    rw [he]
    show b ≤ (p + k) / p / (p - 1)
    rw [Nat.le_div_iff_mul_le (by omega)]
    exact h1
  have hγlim : Tendsto γ atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1').comp he_top
  have hdiff : ∀ k, ‖zs (k + 1) - zs k‖ ≤ γ k := by
    intro k
    obtain ⟨-, -, h3⟩ := hF k (zs k) (le_of_eq (hinv k).1)
    rw [← hzs] at h3
    have hev : (PP p (p + k + 1)).eval (zs k) =
        (((p + k).factorial : ℕ) : PadicComplex p) * zs k ^ (p + k) := by
      rw [evalPP, Finset.sum_range_succ, ← evalPP, (hinv k).2, zero_add]
    rw [hev, norm_mul, norm_pow, (hinv k).1, one_pow, mul_one] at h3
    have h4 := le_trans h3 (fact_bound p (p + k))
    have h5 : (1 / (p:ℝ)) ^ ((p + k) / p) ≤ γ k ^ (p - 1) := by
      rw [hγ]
      dsimp only
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hb0 hb1 (Nat.div_mul_le_self _ _)
    rw [norm_sub_rev]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (hγ0 k) (by omega)).1 (le_trans h4 h5)
  have htail : ∀ N m, N ≤ m → ‖zs m - zs N‖ ≤ γ N := by
    intro N m hNm
    induction m, hNm using Nat.le_induction with
    | base => simp [hγ0 N]
    | succ m hm ih =>
      have : zs (m + 1) - zs N = (zs (m + 1) - zs m) + (zs m - zs N) := by ring
      rw [this]
      exact le_trans (norm_add_le_max _ _)
        (max_le (le_trans (hdiff m) (hγanti hm)) ih)
  have hcs : CauchySeq zs := by
    apply cauchySeq_of_le_tendsto_0 γ _ hγlim
    intro n m N hn hm
    rw [dist_eq_norm]
    have : zs n - zs m = (zs n - zs N) - (zs m - zs N) := by ring
    rw [this, sub_eq_add_neg]
    refine le_trans (norm_add_le_max _ _) (max_le (htail N n hn) ?_)
    rw [norm_neg]; exact htail N m hm
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcs
  have hzN : ∀ N, ‖z - zs N‖ ≤ γ N := by
    intro N
    apply le_of_tendsto ((hz.sub_const (zs N)).norm)
    exact eventually_atTop.2 ⟨N, fun m hm => htail N m hm⟩
  have hz1 : ‖z‖ ≤ 1 := by
    have : z = (z - zs 0) + zs 0 := by ring
    rw [this]
    refine le_trans (norm_add_le_max _ _) (max_le ?_ (le_of_eq (hinv 0).1))
    exact le_trans (hzN 0) (pow_le_one₀ hb0 hb1)
  refine ⟨z, ?_, ?_⟩
  · calc ‖z‖ ^ (p - 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
      _ < (p : ℝ) := by exact_mod_cast hp1
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall (fun N => norm_nonneg _)) _
      (hγlim.comp (tendsto_sub_atTop_nat p))
    rw [eventually_atTop]
    refine ⟨p, fun N hN => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    rw [Function.comp_apply, Nat.add_sub_cancel_left, ← evalPP]
    have h0 := (hinv k).2
    calc ‖(PP p (p + k)).eval z‖ = ‖(PP p (p + k)).eval z - (PP p (p + k)).eval (zs k)‖ := by
          rw [h0, sub_zero]
      _ ≤ ‖z - zs k‖ := lip p _ z (zs k) hz1 (le_of_eq (hinv k).1)
      _ ≤ γ k := hzN k
