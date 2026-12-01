import OMAStatements.S_mo_507311

open OMA.S_mo_507311

namespace OMA.S_mo_507311.Proof

private def iterDiff : List ℚ → (ℚ → ℂ) → ℚ → ℂ
  | [], f, x => f x
  | q :: qs, f, x => iterDiff qs (fun y => f (y + q) - f y) x

private def unitDiff : ℕ → (ℤ → ℂ) → ℤ → ℂ
  | 0, u, x => u x
  | m + 1, u, x => unitDiff m (fun y => u (y + 1) - u y) x

private lemma iterDiff_zero (qs : List ℚ) (x : ℚ) : iterDiff qs (fun _ => 0) x = 0 := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    simp only [iterDiff, sub_self]
    exact ih x

private lemma iterDiff_eq_unitDiff (m : ℕ) (q : ℚ) (f : ℚ → ℂ) (k : ℤ) :
    iterDiff (List.ofFn (fun _ : Fin m => q)) f ((k : ℚ) * q) =
      unitDiff m (fun j : ℤ => f ((j : ℚ) * q)) k := by
  induction m generalizing f k with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ, iterDiff, unitDiff]
    have hfun : (fun y : ℚ => f (y + q) - f y) =
        fun y : ℚ => (fun x => f (x + q) - f x) y := rfl
    have hstep := ih (fun x => f (x + q) - f x) k
    have hfun2 : (fun j : ℤ => f ((j : ℚ) * q + q) - f ((j : ℚ) * q)) =
        fun j : ℤ => f (((j + 1 : ℤ) : ℚ) * q) - f ((j : ℚ) * q) := by
      ext j
      push_cast
      ring_nf
    simpa [hfun2] using hstep

private lemma diff_elim_aux : ∀ (m : ℕ) (U : Finset ℂ) (_ : U.card ≤ m) (c₀ : ℂ) (_ : c₀ ∉ U)
    (α : ℂ → ℂ) (_ : α c₀ ≠ 0) (G : ℂ → ℂ → ℂ)
    (_ : ∀ b z, α c₀ * G c₀ (b + c₀ * z) + ∑ c ∈ U, α c * G c (b + c * z) = 0)
    (z₀ : ℂ) (qs : Fin m → ℚ) (r : ℚ),
    iterDiff (List.ofFn qs) (fun q : ℚ => G c₀ ((q : ℂ) * z₀)) r = 0 := by
  intro m
  induction m with
  | zero =>
    intro U hU c₀ _ α hα G hG z₀ qs r
    have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hU)
    subst hU0
    have h0 := hG ((r : ℂ) * z₀) 0
    simp only [Finset.sum_empty, add_zero, mul_zero] at h0
    have hr : G c₀ ((r : ℂ) * z₀) = 0 := (mul_eq_zero.mp h0).resolve_left hα
    simpa [iterDiff] using hr
  | succ m ih =>
    intro U hU c₀ hc₀ α hα G hG z₀ qs r
    by_cases hUne : U = ∅
    · subst hUne
      have h0 : ∀ q : ℚ, G c₀ ((q : ℂ) * z₀) = 0 := fun q => by
        have hq := hG ((q : ℂ) * z₀) 0
        simp only [Finset.sum_empty, add_zero, mul_zero] at hq
        exact (mul_eq_zero.mp hq).resolve_left hα
      have hfun : (fun q : ℚ => G c₀ ((q : ℂ) * z₀)) = fun _ => 0 := funext h0
      rw [hfun]
      exact iterDiff_zero _ r
    · obtain ⟨c_top, hc_top⟩ := Finset.nonempty_iff_ne_empty.mpr hUne
      let U' := U.erase c_top
      have hU' : U'.card ≤ m := by
        dsimp only [U']
        have := Finset.card_erase_lt_of_mem hc_top
        omega
      have hc₀' : c₀ ∉ U' := fun h => hc₀ (Finset.mem_of_mem_erase h)
      have hne : c_top - c₀ ≠ 0 := sub_ne_zero.mpr fun heq => hc₀ (heq ▸ hc_top)
      let q₀ := qs 0
      let h : ℂ := (q₀ : ℂ) * z₀ / (c_top - c₀)
      let G' : ℂ → ℂ → ℂ := fun c x => G c (x + (c_top - c) * h) - G c x
      have hG' : ∀ b z, α c₀ * G' c₀ (b + c₀ * z) + ∑ c ∈ U', α c * G' c (b + c * z) = 0 := by
        intro b z
        have h1 := hG (b + c_top * h) (z - h)
        have h2 := hG b z
        have hdiff := sub_eq_zero.mpr (h1.trans h2.symm)
        have hsum_split : ∀ (f : ℂ → ℂ),
            ∑ c ∈ U, f c = f c_top + ∑ c ∈ U', f c := fun f =>
          (Finset.add_sum_erase U f hc_top).symm
        rw [hsum_split, hsum_split] at hdiff
        have hc_top_eq : b + c_top * h + c_top * (z - h) = b + c_top * z := by ring
        have hterm : ∀ c : ℂ, b + c_top * h + c * (z - h) = b + c * z + (c_top - c) * h :=
          fun c => by ring
        simp_rw [hc_top_eq, hterm] at hdiff
        have hlin : (α c₀ * G c₀ (b + c₀ * z + (c_top - c₀) * h) +
            (α c_top * G c_top (b + c_top * z) +
              ∑ c ∈ U', α c * G c (b + c * z + (c_top - c) * h))) -
            (α c₀ * G c₀ (b + c₀ * z) +
              (α c_top * G c_top (b + c_top * z) +
                ∑ c ∈ U', α c * G c (b + c * z))) =
            α c₀ * G' c₀ (b + c₀ * z) + ∑ c ∈ U', α c * G' c (b + c * z) := by
          simp only [G', mul_sub, Finset.sum_sub_distrib]
          ring
        rw [← hlin]
        exact hdiff
      have hshift : ∀ q : ℚ, G' c₀ ((q : ℂ) * z₀) = G c₀ (((q + q₀ : ℚ) : ℂ) * z₀) - G c₀ ((q : ℂ) * z₀) := by
        intro q
        have hmul : (c_top - c₀) * h = (q₀ : ℂ) * z₀ := mul_div_cancel₀ _ hne
        simp only [G', hmul, Rat.cast_add, add_mul]
      have hlist : List.ofFn qs = q₀ :: List.ofFn (fun i : Fin m => qs i.succ) :=
        List.ofFn_succ
      rw [hlist, iterDiff]
      have hfun_eq : (fun y : ℚ => G c₀ (((y + q₀ : ℚ) : ℂ) * z₀) - G c₀ ((y : ℂ) * z₀)) =
          fun y : ℚ => G' c₀ ((y : ℂ) * z₀) := by
        ext y
        exact (hshift y).symm
      rw [show (fun y : ℚ => G c₀ ((y + q₀ : ℚ) * z₀) - G c₀ ((y : ℂ) * z₀)) =
          fun y : ℚ => G' c₀ ((y : ℂ) * z₀) from by ext y; exact (hshift y).symm]
      exact ih U' hU' c₀ hc₀' α hα G' hG' z₀ (fun i => qs i.succ) r

private lemma poly_antidiff : ∀ (d : ℕ), ∃ P : Polynomial ℂ, P.natDegree ≤ d + 1 ∧
    ∀ x : ℂ, P.eval (x + 1) - P.eval x = x ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    let Q₀ : Polynomial ℂ := (Polynomial.X + 1) ^ (d + 1) - Polynomial.X ^ (d + 1)
    have hQ₀_deg : Q₀.natDegree ≤ d := by
      have h1 : ((Polynomial.X + 1 : Polynomial ℂ) ^ (d + 1)).natDegree = d + 1 := by
        rw [← Polynomial.C_1, (Polynomial.monic_X_add_C (1 : ℂ)).natDegree_pow,
          Polynomial.natDegree_X_add_C]
        ring
      have h2 : ((Polynomial.X : Polynomial ℂ) ^ (d + 1)).natDegree = d + 1 := by simp
      have hlead : ((Polynomial.X + 1 : Polynomial ℂ) ^ (d + 1)).coeff (d + 1) =
          ((Polynomial.X : Polynomial ℂ) ^ (d + 1)).coeff (d + 1) := by
        have hm1 : ((Polynomial.X + 1 : Polynomial ℂ) ^ (d + 1)).Monic := by
          simpa using (Polynomial.monic_X_add_C (1 : ℂ)).pow (d + 1)
        have hm2 : ((Polynomial.X : Polynomial ℂ) ^ (d + 1)).Monic :=
          Polynomial.monic_X_pow (d + 1)
        have hc1 := hm1.coeff_natDegree
        have hc2 := hm2.coeff_natDegree
        rw [h1] at hc1
        rw [h2] at hc2
        exact hc1.trans hc2.symm
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
      · rw [← hk1]; simp [Q₀, hlead]
      · have hc1 : ((Polynomial.X + 1 : Polynomial ℂ) ^ (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hc2 : ((Polynomial.X : Polynomial ℂ) ^ (d + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [Q₀, hc1, hc2]
    have hex_low : ∀ m : ℕ, m ≤ d → ∀ R : Polynomial ℂ, R.natDegree ≤ m →
        R.coeff d = 0 →
        ∃ S : Polynomial ℂ, S.natDegree ≤ d + 1 ∧
          ∀ x : ℂ, S.eval (x + 1) - S.eval x = R.eval x := by
      intro m hm
      induction m with
      | zero =>
        intro R hR hd0
        rcases eq_or_ne d 0 with rfl | hd_ne
        · have hR0 : R = 0 := Polynomial.ext fun k => by
            by_cases hk : k = 0
            · subst hk; exact hd0
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          subst hR0
          exact ⟨0, by simp, fun _ => by simp⟩
        · have hR0 : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hR
          refine ⟨Polynomial.C (R.coeff 0) * Polynomial.X, ?_, fun x => ?_⟩
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
          · conv_rhs => rw [hR0]
            simp
            ring
      | succ m ihm =>
        intro R hR hd0
        by_cases hsm : m + 1 = d
        · subst hsm
          have hR_lt : R.natDegree ≤ m := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
            · rw [← hk1]; exact hd0
            · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          exact ihm (by omega) R hR_lt hd0
        · have hm_lt : m + 1 < d := lt_of_le_of_ne hm hsm
          let R' := R - Polynomial.C (R.coeff (m + 1)) * Polynomial.X ^ (m + 1)
          have hR'_deg : R'.natDegree ≤ m := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
            rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hk1 | hk1
            · rw [← hk1]; simp [R']
            · have hkR : R.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              have hkX : (Polynomial.C (R.coeff (m + 1)) * Polynomial.X ^ (m + 1)).coeff k = 0 := by
                simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
                rw [if_neg (by omega), mul_zero]
              simp [R', hkR, hkX]
          have hR'_d : R'.coeff d = 0 := by
            have hkX : (Polynomial.C (R.coeff (m + 1)) * Polynomial.X ^ (m + 1)).coeff d = 0 := by
              simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              rw [if_neg (by omega), mul_zero]
            simp [R', hd0, hkX]
          obtain ⟨S₁, hS₁_deg, hS₁⟩ := ihm (by omega) R' hR'_deg hR'_d
          obtain ⟨S₂, hS₂_deg, hS₂⟩ := ih (m + 1) hm_lt
          refine ⟨S₁ + Polynomial.C (R.coeff (m + 1)) * S₂, ?_, fun x => ?_⟩
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le hS₁_deg ?_)
            exact (Polynomial.natDegree_C_mul_le _ _).trans (hS₂_deg.trans (by omega))
          · have hR_eq : R = R' + Polynomial.C (R.coeff (m + 1)) * Polynomial.X ^ (m + 1) := by
              simp [R']
            conv_rhs => rw [hR_eq]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            linear_combination hS₁ x + R.coeff (m + 1) * hS₂ x
    let R₀ := Q₀ - Polynomial.C (Q₀.coeff d) * Polynomial.X ^ d
    have hR₀_deg : R₀.natDegree ≤ d := (Polynomial.natDegree_sub_le _ _).trans
      (max_le hQ₀_deg ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hR₀_d : R₀.coeff d = 0 := by simp [R₀]
    obtain ⟨S₀, hS₀_deg, hS₀⟩ := hex_low d le_rfl R₀ hR₀_deg hR₀_d
    have hQ₀_d : Q₀.coeff d = (d + 1 : ℂ) := by
      have hbin : (Polynomial.X + 1 : Polynomial ℂ) ^ (d + 1) =
          ∑ i ∈ Finset.range (d + 2), Polynomial.C (((d + 1).choose i : ℂ)) * Polynomial.X ^ i := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [mul_comm, mul_assoc]
      have hX_d : ((Polynomial.X : Polynomial ℂ) ^ (d + 1)).coeff d = 0 := by
        simp [Polynomial.coeff_X_pow]
      simp only [Q₀, Polynomial.coeff_sub, hX_d, sub_zero, hbin, Polynomial.finsetSum_coeff,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
      rw [if_pos (by omega), Nat.choose_succ_self_right]
      push_cast; ring
    have hd1_ne : (d + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    refine ⟨Polynomial.C ((d + 1 : ℂ)⁻¹) * (Polynomial.X ^ (d + 1) - S₀), ?_, fun x => ?_⟩
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) hS₀_deg)
    · have hQ₀_eval : (x + 1) ^ (d + 1) - x ^ (d + 1) = R₀.eval x + (d + 1 : ℂ) * x ^ d := by
        have hev : Q₀.eval x = (R₀ + Polynomial.C (Q₀.coeff d) * Polynomial.X ^ d).eval x := by
          simp [R₀]
        simpa [Q₀, hQ₀_d] using hev
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hS₀x := hS₀ x
      calc
        ((d + 1 : ℂ)⁻¹ * ((x + 1) ^ (d + 1) - S₀.eval (x + 1)) -
            (d + 1 : ℂ)⁻¹ * (x ^ (d + 1) - S₀.eval x)) =
            (d + 1 : ℂ)⁻¹ * (((x + 1) ^ (d + 1) - x ^ (d + 1)) - (S₀.eval (x + 1) - S₀.eval x)) := by
          ring
        _ = (d + 1 : ℂ)⁻¹ * ((d + 1 : ℂ) * x ^ d) := by
          rw [hQ₀_eval, hS₀x]; ring
        _ = x ^ d := by
          field_simp [hd1_ne]

private lemma poly_antidiff_general (m : ℕ) (R : Polynomial ℂ) (hR : R.natDegree < m) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧ ∀ x : ℂ, P.eval (x + 1) - P.eval x = R.eval x := by
  have hsum : R = ∑ d ∈ Finset.range m, Polynomial.C (R.coeff d) * Polynomial.X ^ d := by
    refine Polynomial.ext fun k => ?_
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hterm : ∀ d ∈ Finset.range m, ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
      ∀ x : ℂ, P.eval (x + 1) - P.eval x = R.coeff d * x ^ d := by
    intro d hd
    obtain ⟨P, hPdeg, hP⟩ := poly_antidiff d
    have hdm : d + 1 ≤ m := Finset.mem_range.mp hd
    refine ⟨Polynomial.C (R.coeff d) * P, (Polynomial.natDegree_C_mul_le _ _).trans (hPdeg.trans hdm),
      fun x => ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    linear_combination R.coeff d * hP x
  choose P hPdeg hP using fun (d : ℕ) (hd : d ∈ Finset.range m) => hterm d hd
  refine ⟨∑ d ∈ (Finset.range m).attach, P d.1 d.2, ?_, fun x => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => hPdeg d.1 d.2
  · simp only [Polynomial.eval_finset_sum, ← Finset.sum_sub_distrib]
    have hsum_eval : R.eval x = ∑ d ∈ Finset.range m, R.coeff d * x ^ d := by
      conv_lhs => rw [hsum]
      simp [Polynomial.eval_finset_sum]
    rw [hsum_eval]
    rw [← Finset.sum_attach (Finset.range m) (fun d => R.coeff d * x ^ d)]
    exact Finset.sum_congr rfl fun d _ => hP d.1 d.2 x

private lemma int_poly_of_unit_diff : ∀ (m : ℕ) (u : ℤ → ℂ), 1 ≤ m →
    (∀ k : ℤ, unitDiff m u k = 0) →
    ∃ P : Polynomial ℂ, P.natDegree < m ∧ ∀ k : ℤ, u k = P.eval (k : ℂ) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m ih =>
    intro u _ hu
    by_cases hm0 : m = 0
    · subst hm0
      have hconst : ∀ k : ℤ, u k = u 0 := by
        intro k
        induction k using Int.induction_on with
        | zero => rfl
        | succ k ihk =>
          have h1 := hu k
          simp only [unitDiff] at h1
          exact (sub_eq_zero.mp h1).trans ihk
        | pred k ihk =>
          have h1 := hu (-↑k - 1)
          simp only [unitDiff] at h1
          have heq : (-↑k - 1 : ℤ) + 1 = -↑k := by omega
          rw [heq] at h1
          exact (sub_eq_zero.mp h1).symm.trans ihk
      exact ⟨Polynomial.C (u 0), by simp, fun k => by simp [hconst k]⟩
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hu' : ∀ k : ℤ, unitDiff m (fun y => u (y + 1) - u y) k = 0 := fun k => by
        simpa [unitDiff] using hu k
      obtain ⟨Q, hQdeg, hQ⟩ := ih (fun y => u (y + 1) - u y) hm1 hu'
      obtain ⟨P₀, hP₀deg, hP₀⟩ := poly_antidiff_general m Q hQdeg
      let c := u 0 - P₀.eval 0
      have hdiff_const : ∀ k : ℤ, u k - P₀.eval (k : ℂ) = c := by
        intro k
        induction k using Int.induction_on with
        | zero => simp [c]
        | succ k ihk =>
          have hstep : u (k + 1) - P₀.eval ((k + 1 : ℤ) : ℂ) = u k - P₀.eval (k : ℂ) := by
            have hk1 := hQ k
            have hk2 := hP₀ (k : ℂ)
            push_cast
            linear_combination hk1 - hk2
          exact hstep.trans ihk
        | pred k ihk =>
          have hstep : u (-↑k) - P₀.eval ((-↑k : ℤ) : ℂ) =
              u (-↑k - 1) - P₀.eval ((-↑k - 1 : ℤ) : ℂ) := by
            have hk1 := hQ (-↑k - 1)
            have hk2 := hP₀ ((-↑k - 1 : ℤ) : ℂ)
            have heq : ((-↑k - 1 : ℤ) : ℂ) + 1 = ((-↑k : ℤ) : ℂ) := by push_cast; ring
            rw [heq] at hk2
            have heqz : (-↑k - 1 : ℤ) + 1 = -↑k := by omega
            rw [heqz] at hk1
            linear_combination hk1 - hk2
          exact ihk.symm.trans hstep |>.symm
      refine ⟨P₀ + Polynomial.C c, ?_, fun k => ?_⟩
      · exact (Polynomial.natDegree_add_le _ _).trans_lt
          (max_lt (by omega) (by simp))
      · simp only [Polynomial.eval_add, Polynomial.eval_C]
        linear_combination hdiff_const k

private lemma rat_poly_of_iterDiff_eq_zero (m : ℕ) (hm : 1 ≤ m) (f : ℚ → ℂ)
    (hf : ∀ (qs : Fin m → ℚ) (r : ℚ), iterDiff (List.ofFn qs) f r = 0) :
    ∃ P : Polynomial ℂ, P.natDegree < m ∧ ∀ r : ℚ, f r = P.eval (r : ℂ) := by
  have hf_int : ∀ k : ℤ, unitDiff m (fun j : ℤ => f (j : ℚ)) k = 0 := by
    intro k
    have h1 := hf (fun _ => (1 : ℚ)) (k : ℚ)
    have heq : iterDiff (List.ofFn (fun _ : Fin m => (1 : ℚ))) f (k : ℚ) =
        unitDiff m (fun j : ℤ => f (j : ℚ)) k := by
      simpa using iterDiff_eq_unitDiff m 1 f k
    exact heq.symm.trans h1
  obtain ⟨P, hPdeg, hP⟩ := int_poly_of_unit_diff m (fun j : ℤ => f (j : ℚ)) hm hf_int
  refine ⟨P, hPdeg, fun r => ?_⟩
  let d : ℕ := r.den
  have hd_pos : 0 < d := r.pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hf_d : ∀ k : ℤ, unitDiff m (fun j : ℤ => f ((j : ℚ) * (1 / d : ℚ))) k = 0 := by
    intro k
    have h1 := hf (fun _ => (1 / d : ℚ)) ((k : ℚ) * (1 / d : ℚ))
    have heq := iterDiff_eq_unitDiff m (1 / d : ℚ) f k
    exact heq.symm.trans h1
  obtain ⟨Q, hQdeg, hQ⟩ := int_poly_of_unit_diff m (fun j : ℤ => f ((j : ℚ) * (1 / d : ℚ))) hm hf_d
  let P' : Polynomial ℂ := P.comp (Polynomial.C ((d : ℂ)⁻¹) * Polynomial.X)
  have hP'_deg : P'.natDegree < m := by
    have hdeg := Polynomial.natDegree_comp_le (p := P) (q := Polynomial.C ((d : ℂ)⁻¹) * Polynomial.X)
    have hq : (Polynomial.C ((d : ℂ)⁻¹) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact (hdeg.trans (Nat.mul_le_mul_left _ hq)).trans_lt (by simpa using hPdeg)
  have heval_agree : ∀ j : ℕ, Q.eval ((j * d : ℕ) : ℂ) = P'.eval ((j * d : ℕ) : ℂ) := by
    intro j
    have h1 := (hQ (j * d : ℕ)).symm
    have h2 : f (((j * d : ℕ) : ℚ) * (1 / d : ℚ)) = f (j : ℚ) := by
      congr 1
      push_cast
      have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      field_simp [hdq]
    have h3 : f (j : ℚ) = P.eval (j : ℂ) := by
      simpa using hP (j : ℤ)
    have h4 : P.eval (j : ℂ) = P'.eval ((j * d : ℕ) : ℂ) := by
      simp only [P', Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      congr 1
      push_cast
      field_simp [hd_ne]
    simpa [Nat.cast_mul] using h1.trans (h2.trans (h3.trans h4))
  have hPQ : Q = P' := by
    by_contra hne
    have hdiff_ne : Q - P' ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_deg : (Q - P').natDegree < m :=
      (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hQdeg hP'_deg)
    let pts : Finset ℂ := (Finset.range m).image fun j : ℕ => ((j * d : ℕ) : ℂ)
    have hpts_card : pts.card = m := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range m
      · intro a b hab
        have hab' : (a * d : ℕ) = b * d := Nat.cast_injective hab
        exact Nat.eq_of_mul_eq_mul_right hd_pos hab'
    have hroots : ∀ z ∈ pts, (Q - P').IsRoot z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
      have h1 := heval_agree j
      push_cast at h1
      simp [Polynomial.IsRoot, h1]
    have hle : pts.card ≤ (Q - P').roots.card := by
      have hsub : pts ⊆ (Q - P').roots.toFinset := by
        intro z hz
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdiff_ne).mpr (hroots z hz))
      exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have hdeg := Polynomial.card_roots' (Q - P')
    omega
  rw [← Rat.num_div_den r]
  have h1 := hQ r.num
  have h2 : (r.num : ℚ) * (1 / d : ℚ) = (r.num : ℚ) / (d : ℚ) := by ring
  rw [h2] at h1
  rw [h1, hPQ]
  simp only [P', Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  congr 1
  push_cast
  ring

private lemma poly_inv_kill (m : ℕ) (hm1 : 1 ≤ m) (z₀ : ℂ) (hz₀ : z₀ ≠ 0)
    (P₁ P₂ : Polynomial ℂ) (hP₁_deg : P₁.natDegree < m)
    (hP₁_0 : P₁.coeff 0 = 0) (hP₂_0 : P₂.coeff 0 = 0)
    (hrel : ∀ r : ℚ, r ≠ 0 → P₂.eval (r : ℂ) = -((r : ℂ) * z₀) * P₁.eval ((r : ℂ)⁻¹)) :
    P₂ = 0 := by
  have hXP₂ : Polynomial.X ∣ P₂ := Polynomial.X_dvd_iff.mpr hP₂_0
  let LHS : Polynomial ℂ := Polynomial.X ^ (m - 1) * P₂
  let RHS : Polynomial ℂ := Polynomial.C (-z₀) *
    ∑ k ∈ Finset.Ico 1 m, Polynomial.C (P₁.coeff k) * Polynomial.X ^ (m - k)
  have hagree : ∀ n : ℕ, LHS.eval ((n + 1 : ℕ) : ℂ) = RHS.eval ((n + 1 : ℕ) : ℂ) := by
    intro n
    let r : ℚ := (n + 1 : ℚ)
    have hr_q : r ≠ 0 := by positivity
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr_q
    have hr_eq : ((n + 1 : ℕ) : ℂ) = (r : ℂ) := by push_cast [r]; rfl
    rw [hr_eq]
    have hLHS : LHS.eval (r : ℂ) = (r : ℂ) ^ (m - 1) * P₂.eval (r : ℂ) := by
      simp [LHS]
    have hP₁_sum : P₁.eval ((r : ℂ)⁻¹) =
        ∑ k ∈ Finset.Ico 1 m, P₁.coeff k * ((r : ℂ)⁻¹) ^ k := by
      have hrange : P₁.eval ((r : ℂ)⁻¹) = ∑ k ∈ Finset.range m, P₁.coeff k * ((r : ℂ)⁻¹) ^ k :=
        Polynomial.eval_eq_sum_range' hP₁_deg _
      rw [hrange]
      have hm_pos : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hm_pos, hP₁_0, zero_mul, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hLHS, hrel r hr_q, hP₁_sum]
    simp only [RHS, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm1
    have hpow : (r : ℂ) ^ (m - 1) * (r : ℂ) * ((r : ℂ)⁻¹) ^ k = (r : ℂ) ^ (m - k) := by
      have h1 : (r : ℂ) ^ (m - 1) * (r : ℂ) = (r : ℂ) ^ m := by
        rw [← pow_succ, hm_eq]
      rw [h1, inv_pow, ← zpow_natCast (r : ℂ) m, ← zpow_natCast (r : ℂ) k,
        ← zpow_neg, ← zpow_add₀ hr_ne]
      have hmk : ((m - k : ℕ) : ℤ) = (m : ℤ) + -(k : ℤ) := by
        rw [Int.ofNat_sub hk.2.le]; ring
      rw [← hmk, zpow_natCast]
    calc
      (r : ℂ) ^ (m - 1) * (-((r : ℂ) * z₀) * (P₁.coeff k * (r : ℂ)⁻¹ ^ k)) =
          (-z₀) * (P₁.coeff k * ((r : ℂ) ^ (m - 1) * (r : ℂ) * (r : ℂ)⁻¹ ^ k)) := by ring
      _ = (-z₀) * (P₁.coeff k * (r : ℂ) ^ (m - k)) := by rw [hpow]
  have hLR : LHS = RHS := by
    by_contra hne
    have hsub : LHS - RHS ≠ 0 := sub_ne_zero.mpr hne
    let Npts := (LHS - RHS).natDegree + 1
    let pts : Finset ℂ := (Finset.range Npts).image fun n : ℕ => ((n + 1 : ℕ) : ℂ)
    have hpts_card : pts.card = Npts := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_range Npts
      · intro a b hab
        have := Nat.cast_injective hab
        omega
    have hsub_sub : pts ⊆ (LHS - RHS).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      have h1 := hagree n
      push_cast at h1
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub).mpr (by
        simp [Polynomial.IsRoot, h1]))
    have hle := (Finset.card_le_card hsub_sub).trans (Multiset.toFinset_card_le _)
    have hdeg := Polynomial.card_roots' (LHS - RHS)
    omega
  have hXm_LHS : Polynomial.X ^ m ∣ LHS := by
    rcases hXP₂ with ⟨Q, rfl⟩
    refine ⟨Q, ?_⟩
    calc
      Polynomial.X ^ (m - 1) * (Polynomial.X * Q) =
          (Polynomial.X ^ (m - 1) * Polynomial.X) * Q := by ring
      _ = Polynomial.X ^ m * Q := by rw [← pow_succ, Nat.sub_add_cancel hm1]
  have hRHS_deg : RHS.natDegree ≤ m - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd => ?_
    simp only [RHS, Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    have hzero : ∑ k ∈ Finset.Ico 1 m, P₁.coeff k * (if d = m - k then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      rw [if_neg (by omega), mul_zero]
    rw [hzero, mul_zero]
  have hRHS_zero : RHS = 0 := by
    have hXm_RHS : Polynomial.X ^ m ∣ RHS := hLR ▸ hXm_LHS
    rcases hXm_RHS with ⟨Q, hQ⟩
    by_contra hR0
    have hQ0 : Q ≠ 0 := fun h => hR0 (by simp [hQ, h])
    have hdeg_eq : RHS.natDegree = m + Q.natDegree := by
      rw [hQ, Polynomial.natDegree_mul (pow_ne_zero m Polynomial.X_ne_zero) hQ0,
        Polynomial.natDegree_X_pow]
    omega
  have hLHS_zero : LHS = 0 := hLR.trans hRHS_zero
  have hXne : (Polynomial.X : Polynomial ℂ) ^ (m - 1) ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  exact (mul_eq_zero.mp hLHS_zero).resolve_left hXne

end OMA.S_mo_507311.Proof

theorem OMA.solution : type_of% @OMA.S_mo_507311.main := by
  intro W hW_h hW_u hW_s
  by_cases hbot : W = ⊥
  · left; exact hbot
  · right
    by_contra htop
    haveI : Nontrivial (N ⧸ W) := Submodule.Quotient.nontrivial_iff.mpr htop
    obtain ⟨q, hq0⟩ := exists_ne (0 : N ⧸ W)
    let bQ := Module.Basis.ofVectorSpace ℂ (N ⧸ W)
    have hex_i : ∃ i, bQ.repr q i ≠ 0 := by
      by_contra h
      push_neg at h
      apply hq0
      have hr0 : bQ.repr q = 0 := Finsupp.ext h
      exact bQ.repr.injective (hr0.trans bQ.repr.map_zero.symm)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let L : N →ₗ[ℂ] ℂ := (bQ.coord i₀).comp W.mkQ
    have hLW : ∀ w ∈ W, L w = 0 := by
      intro w hw
      simp [L, (Submodule.Quotient.mk_eq_zero W).mpr hw]
    have hLne : L ≠ 0 := by
      obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective W q
      intro h0
      have := congrArg (fun (f : N →ₗ[ℂ] ℂ) => f x) h0
      simp only [L, LinearMap.comp_apply, Submodule.mkQ_apply, hx, Module.Basis.coord_apply,
        LinearMap.zero_apply] at this
      exact hi₀ this
    let φ : ℂ → ℂ := fun z => L (f z)
    let ψ : ℂ → ℂ := fun z => L (s (f z))
    have hφ0 : φ 0 = 0 := by simp [φ, f]
    have hψ0 : ψ 0 = 0 := by simp [ψ, f]
    have hψ_eq : ∀ z : ℂ, z ≠ 0 → ψ z = (-z) * φ (-z⁻¹) := by
      intro z hz
      have hf : f z = Finsupp.single (Units.mk0 z hz) 1 := by simp [f, hz]
      have hs : s (f z) = (-z) • f (-z⁻¹) := by
        rw [hf, s, Finsupp.linearCombination_single]
        simp
      dsimp only [ψ]
      rw [hs, map_smul, smul_eq_mul]
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    let S : Finset ℂˣ := v.support
    have hS_ne : S.Nonempty := Finsupp.support_nonempty_iff.mpr hv0
    obtain ⟨c₁, hc₁⟩ := hS_ne
    have hv_sum : v = ∑ c ∈ S, v c • f (c : ℂ) := by
      conv_lhs => rw [← Finsupp.sum_single v, Finsupp.sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp [f, c.ne_zero]
    have hdiff_eq : ∀ (g : ℂ → ℂ), (∀ w ∈ W, L w = 0) →
        (g = φ ∨ g = ψ) →
        ∀ b z : ℂ, ∑ c ∈ S, v c * g (b + (c : ℂ) * z) - (∑ c ∈ S, v c) * g b = 0 := by
      intro g hgL hg_or b z
      by_cases hz : z = 0
      · subst hz; simp [mul_zero, ← Finset.sum_mul]
      · have hsq : ∃ w : ℂ, w ^ 2 = z := by
          have hdeg : (Polynomial.X ^ 2 - Polynomial.C z : Polynomial ℂ).degree ≠ 0 := by
            rw [Polynomial.degree_X_pow_sub_C (by norm_num) z]
            decide
          obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C z) hdeg
          exact ⟨w, sub_eq_zero.mp (by simpa using hw)⟩
        obtain ⟨w, hw⟩ := hsq
        have hw0 : w ≠ 0 := fun h0 => hz (by rw [← hw, h0]; norm_num)
        let t : ℂˣ := Units.mk0 w hw0
        have ht2 : (t : ℂ) ^ 2 = z := hw
        have hw1 : h t v ∈ W := hW_h t v hvW
        have hw2 : u b (h t v) ∈ W := hW_u b _ hw1
        have hw3 : s (u b (h t v)) ∈ W := hW_s _ hw2
        have hcalc : ∀ c : ℂˣ, u b (h t (f (c : ℂ))) =
            (t : ℂ)⁻¹ • (f (b + (c : ℂ) * z) - f b) := by
          intro c
          have hfc : f (c : ℂ) = Finsupp.single c 1 := by simp [f, c.ne_zero]
          have hcz : (c : ℂ) * z ≠ 0 := mul_ne_zero c.ne_zero hz
          have hfcz : f ((c : ℂ) * z) =
              Finsupp.single (Units.mk0 ((c : ℂ) * z) hcz) 1 := by
            simp [f, hcz]
          rw [hfc, h, Finsupp.linearCombination_single]
          simp only [one_smul, map_smul, ht2]
          rw [hfcz, u, Finsupp.linearCombination_single]
          simp only [one_smul, Units.val_mk0]
        have hu_ht : u b (h t v) = (t : ℂ)⁻¹ • ∑ c ∈ S, v c • (f (b + (c : ℂ) * z) - f b) := by
          conv_lhs => rw [hv_sum, map_sum, map_sum]
          simp only [map_smul, hcalc, Finset.smul_sum, smul_comm (v _) (t : ℂ)⁻¹]
        have hres : (t : ℂ)⁻¹ * (∑ c ∈ S, v c * g (b + (c : ℂ) * z) - (∑ c ∈ S, v c) * g b) = 0 := by
          rcases hg_or with rfl | rfl
          · have h0 := hgL _ hw2
            rw [hu_ht, map_smul, map_sum, smul_eq_mul] at h0
            simpa [map_smul, map_sub, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
              ← Finset.sum_mul, φ] using h0
          · have h0 := hgL _ hw3
            rw [hu_ht, map_smul, map_sum, map_smul, smul_eq_mul] at h0
            simpa [map_smul, map_sub, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
              ← Finset.sum_mul, ψ] using h0
        exact (mul_eq_zero.mp hres).resolve_left (inv_ne_zero t.ne_zero)
    let U : Finset ℂ := insert 0 ((S.erase c₁).image ((↑) : ℂˣ → ℂ))
    have hc₁U : (c₁ : ℂ) ∉ U := by
      simp only [U, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
      rintro (h0 | ⟨c, ⟨hne, _⟩, hc⟩)
      · exact c₁.ne_zero h0
      · exact hne (Units.ext hc)
    let α : ℂ → ℂ := fun w =>
      if hw : w = 0 then -(∑ c ∈ S, v c) else v (Units.mk0 w hw)
    have hmk : ∀ u : ℂˣ, Units.mk0 (u : ℂ) u.ne_zero = u := fun u => by ext; rfl
    have hαc₁ : α (c₁ : ℂ) ≠ 0 := by
      simp only [α, dif_neg c₁.ne_zero, hmk]
      exact Finsupp.mem_support_iff.mp hc₁
    have hsum_alpha : ∀ (g : ℂ → ℂ) (b z : ℂ),
        α (c₁ : ℂ) * g (b + (c₁ : ℂ) * z) + ∑ c ∈ U, α c * g (b + c * z) =
          ∑ c ∈ S, v c * g (b + (c : ℂ) * z) - (∑ c ∈ S, v c) * g b := by
      intro g b z
      have h0_not : (0 : ℂ) ∉ (S.erase c₁).image ((↑) : ℂˣ → ℂ) := by
        simp only [Finset.mem_image, Finset.mem_erase]
        rintro ⟨c, _, hc⟩
        exact c.ne_zero hc
      rw [Finset.sum_insert h0_not]
      have h0 : α 0 * g (b + 0 * z) = -(∑ c ∈ S, v c) * g b := by simp [α]
      have himg : ∑ c ∈ (S.erase c₁).image ((↑) : ℂˣ → ℂ), α c * g (b + c * z) =
          ∑ c ∈ S.erase c₁, v c * g (b + (c : ℂ) * z) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun c _ => ?_
          simp [α, c.ne_zero]
        · intro a _ b' _ hab
          exact Units.ext hab
      rw [h0, himg]
      have hS_split : ∑ c ∈ S, v c * g (b + (c : ℂ) * z) =
          v c₁ * g (b + (c₁ : ℂ) * z) + ∑ c ∈ S.erase c₁, v c * g (b + (c : ℂ) * z) :=
        (Finset.add_sum_erase S (fun c => v c * g (b + (c : ℂ) * z)) hc₁).symm
      rw [hS_split]
      have hc₁_eq : α (c₁ : ℂ) = v c₁ := by simp [α, c₁.ne_zero]
      rw [hc₁_eq]
      ring
    obtain ⟨m, hm1, hmU⟩ : ∃ m : ℕ, 1 ≤ m ∧ U.card ≤ m :=
      ⟨max 1 U.card, le_max_left 1 U.card, le_max_right 1 U.card⟩
    have hpoly : ∀ (g : ℂ → ℂ), (g = φ ∨ g = ψ) → ∀ z₀ : ℂ,
        ∃ P : Polynomial ℂ, P.natDegree < m ∧ ∀ r : ℚ, g ((r : ℂ) * z₀) = P.eval (r : ℂ) := by
      intro g hgor z₀
      refine OMA.S_mo_507311.Proof.rat_poly_of_iterDiff_eq_zero m hm1
        (fun r => g ((r : ℂ) * z₀)) fun qs r => ?_
      exact OMA.S_mo_507311.Proof.diff_elim_aux m U hmU (c₁ : ℂ) hc₁U α hαc₁ (fun _ x => g x)
        (fun b z => by rw [hsum_alpha]; exact hdiff_eq g hLW hgor b z) z₀ qs r
    have hψ_zero : ∀ z₀ : ℂ, z₀ ≠ 0 → ψ z₀ = 0 := by
      intro z₀ hz₀
      obtain ⟨P₁, hP₁_deg, hP₁⟩ := hpoly φ (Or.inl rfl) (-z₀⁻¹)
      obtain ⟨P₂, hP₂_deg, hP₂⟩ := hpoly ψ (Or.inr rfl) z₀
      have hP₁_0 : P₁.coeff 0 = 0 := by
        have h0 := hP₁ 0
        rw [Rat.cast_zero, zero_mul, hφ0, Polynomial.eval_eq_sum_range' hP₁_deg,
          Finset.sum_eq_single 0] at h0
        · simpa using h0.symm
        · intro k _ hk; simp [hk]
        · intro h0'; exact absurd (Finset.mem_range.mpr (by omega)) h0'
      have hP₂_0 : P₂.coeff 0 = 0 := by
        have h0 := hP₂ 0
        rw [Rat.cast_zero, zero_mul, hψ0, Polynomial.eval_eq_sum_range' hP₂_deg,
          Finset.sum_eq_single 0] at h0
        · simpa using h0.symm
        · intro k _ hk; simp [hk]
        · intro h0'; exact absurd (Finset.mem_range.mpr (by omega)) h0'
      have hP₂_zero := OMA.S_mo_507311.Proof.poly_inv_kill m hm1 z₀ hz₀ P₁ P₂ hP₁_deg hP₁_0 hP₂_0
        fun r hr => by
          have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr
          have h1 := (hP₂ r).symm
          have h2 := hψ_eq ((r : ℂ) * z₀) (mul_ne_zero hr_ne hz₀)
          have hinv : -((r : ℂ) * z₀)⁻¹ = ((r⁻¹ : ℚ) : ℂ) * (-z₀⁻¹) := by
            push_cast; ring
          have h3 := hP₁ r⁻¹
          rw [← hinv] at h3
          rw [h1, h2, h3]
          push_cast; rfl
      have h1 := hP₂ 1
      simpa [hP₂_zero] using h1
    have hφ_zero : ∀ z : ℂ, φ z = 0 := by
      intro z
      by_cases hz : z = 0
      · subst hz; exact hφ0
      · have hz' : -z⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hz)
        have h1 := hψ_zero (-z⁻¹) hz'
        rw [hψ_eq (-z⁻¹) hz'] at h1
        have hmul : -(-z⁻¹) ≠ 0 := by simp [hz]
        have h2 := (mul_eq_zero.mp h1).resolve_left hmul
        simpa [inv_inv, neg_neg] using h2
    apply hLne
    ext c
    have hc : L (Finsupp.single c (1 : ℂ)) = 0 := by
      have hf : f (c : ℂ) = Finsupp.single c 1 := by simp [f, c.ne_zero]
      rw [← hf]
      exact hφ_zero (c : ℂ)
    simpa using hc
