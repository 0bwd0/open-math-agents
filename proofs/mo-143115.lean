import OMAStatements.S_mo_143115

open OMA.S_mo_143115

private lemma log_ge_one_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 1 < (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Real.exp_one_lt_d9]
  have hlog : (1 : ℝ) < Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp
  exact le_of_lt hlog

private lemma hd_bool_true {n : ℕ} (hn : 3 ≤ n) :
    Hd (fun e : Edge n => decide (e.1.1.val = 0 ∧ e.1.2.val = 1)) 1 = 1 := by
  set G : Edge n → Bool := fun e => decide (e.1.1.val = 0 ∧ e.1.2.val = 1)
  have hadj0 : ∀ j : Fin n, adj G ⟨0, by omega⟩ j = decide (j.val = 1) := by
    intro j
    by_cases hj0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj]
      simp [adj]
    · have h0j : (⟨0, by omega⟩ : Fin n) < j := by
        simp only [Fin.lt_def]
        omega
      rw [adj, dif_pos h0j]
      simp [G]
  have hlevel1 : ∀ j : Fin n, walkLevel G 1 j = if j.val = 1 then 1 else 0 := by
    intro j
    rw [walkLevel]
    by_cases hj0 : j.val = 0
    · simp [hj0]
    · rw [if_neg hj0]
      have h0 : ∑ i : Fin n, walkLevel G 0 i * (if adj G i j = true then (1 : ℝ) else 0) =
          walkLevel G 0 ⟨0, by omega⟩ * (if adj G ⟨0, by omega⟩ j = true then 1 else 0) := by
        refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin n) ?_ ?_
        · intro i _ hi
          have hi0 : i.val ≠ 0 := fun h => hi (Fin.ext h)
          simp [walkLevel, hi0]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [h0]
      simp [walkLevel, hadj0 j]
  simp only [Hd, Finset.Icc_self, Finset.sum_singleton]
  simp_rw [hlevel1]
  rw [Finset.sum_eq_single ⟨1, by omega⟩]
  · simp
  · intro j _ hj
    have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
    simp [hj1]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma hd_bool_false {n : ℕ} :
    Hd (fun _ : Edge n => false) 1 = 0 := by
  have hlevel1 : ∀ j : Fin n, walkLevel (fun _ : Edge n => false) 1 j = 0 := by
    intro j
    rw [walkLevel]
    split_ifs
    · rfl
    · refine Finset.sum_eq_zero fun i _ => ?_
      simp [adj]
  simp only [Hd, Finset.Icc_self, Finset.sum_singleton]
  simp [hlevel1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_143115.main) := by
  rintro ⟨c, c', hc, hc', hmain⟩
  obtain ⟨n, hn3, hn2c', hn4cc'⟩ :
      ∃ n : ℕ, 3 ≤ n ∧ 2 * c' < (n : ℝ) ∧ (4 * c * c') ^ 2 < (n : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max (max (3 : ℝ) (2 * c')) ((4 * c * c') ^ 2))
    refine ⟨m, ?_, ?_, ?_⟩
    · have h3 : (3 : ℝ) < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hm
      exact_mod_cast h3.le
    · exact lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    · exact lt_of_le_of_lt (le_max_right _ _) hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let e0 : Edge n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  have he_eq : ∀ e : Edge n, (e.1.1.val = 0 ∧ e.1.2.val = 1) ↔ e = e0 := by
    intro e
    constructor
    · rintro ⟨h1, h2⟩
      exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · intro h
      subst h
      exact ⟨rfl, rfl⟩
  let q : ℝ := 2 * c' / (n : ℝ)
  have hq_pos : 0 < q := by positivity
  have hq_lt_one : q < 1 := by
    rw [div_lt_one hn_pos]
    exact hn2c'
  let weights : Bool → ℝ := fun b => if b then q else 1 - q
  let G : Bool → Edge n → Bool := fun b e => if b then decide (e.1.1.val = 0 ∧ e.1.2.val = 1) else false
  let p : Edge n → ℝ := fun e => if e.1.1.val = 0 ∧ e.1.2.val = 1 then q else 0
  have hlaw : IsIndependentBernoulliLaw Bool weights G p := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b
      cases b
      · simpa [weights] using sub_nonneg.mpr hq_lt_one.le
      · simpa [weights] using hq_pos.le
    · simp [weights]
    · intro e
      by_cases he : e.1.1.val = 0 ∧ e.1.2.val = 1
      · simp only [p, if_pos he]
        exact ⟨hq_pos.le, hq_lt_one.le⟩
      · simp only [p, if_neg he]
        norm_num
    · intro S
      by_cases he0 : e0 ∈ S
      · by_cases hother : ∃ e ∈ S, e ≠ e0
        · obtain ⟨e, heS, hne⟩ := hother
          have he_neg : ¬ (e.1.1.val = 0 ∧ e.1.2.val = 1) := fun h => hne ((he_eq e).1 h)
          have hsum0 : (∑ ω : Bool, if ∀ a ∈ S, G ω a = true then weights ω else 0) = 0 := by
            refine Finset.sum_eq_zero fun ω _ => ?_
            have hfalse : ¬ (∀ a ∈ S, G ω a = true) := by
              intro h
              have := h e heS
              cases ω <;> simp [G, he_neg] at this
            simp [hfalse]
          have hprod0 : (∏ a ∈ S, p a) = 0 := by
            refine Finset.prod_eq_zero heS ?_
            simp [p, he_neg]
          rw [hsum0, hprod0]
        · push Not at hother
          have hS : S = {e0} := by
            ext e
            exact ⟨fun he => Finset.mem_singleton.mpr (hother e he),
              fun he => (Finset.mem_singleton.mp he) ▸ he0⟩
          subst hS
          rw [Finset.prod_singleton, Fintype.sum_bool]
          have ht : ∀ a ∈ ({e0} : Finset (Edge n)), G true a = true := by
            intro a ha
            rw [Finset.mem_singleton.mp ha]
            simp [G, e0]
          have hf : ¬ (∀ a ∈ ({e0} : Finset (Edge n)), G false a = true) := by simp [G]
          rw [if_pos ht, if_neg hf]
          simp [weights, p, e0]
      · have hS : S = ∅ ∨ ∃ e ∈ S, e ≠ e0 := by
          by_cases hne : S = ∅
          · exact Or.inl hne
          · obtain ⟨e, heS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
            exact Or.inr ⟨e, heS, fun h => he0 (h ▸ heS)⟩
        rcases hS with rfl | ⟨e, heS, hne⟩
        · simp [weights]
        · have he_neg : ¬ (e.1.1.val = 0 ∧ e.1.2.val = 1) := fun h => hne ((he_eq e).1 h)
          have hsum0 : (∑ ω : Bool, if ∀ a ∈ S, G ω a = true then weights ω else 0) = 0 := by
            refine Finset.sum_eq_zero fun ω _ => ?_
            have hfalse : ¬ (∀ a ∈ S, G ω a = true) := by
              intro h
              have := h e heS
              cases ω <;> simp [G, he_neg] at this
            simp [hfalse]
          have hprod0 : (∏ a ∈ S, p a) = 0 := by
            refine Finset.prod_eq_zero heS ?_
            simp [p, he_neg]
          rw [hsum0, hprod0]
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := log_ge_one_of_three_le hn3
  have hbound := hmain n hn3 1 le_rfl (by simpa using hlog1) Bool weights G p hlaw
  have htrue : Hd (G true) 1 = 1 := hd_bool_true hn3
  have hfalse : Hd (G false) 1 = 0 := hd_bool_false
  have hmean : MeanHd Bool weights G 1 = q := by
    simp [MeanHd, weights, htrue, hfalse]
  have hlog_bound : Real.log (n : ℝ) < 2 * Real.sqrt (n : ℝ) := by
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hlog_lt : Real.log (Real.sqrt (n : ℝ)) < Real.sqrt (n : ℝ) :=
      lt_of_le_of_lt (Real.log_le_sub_one_of_pos hsq_pos) (by linarith)
    have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      have hnn : (n : ℝ) = (Real.sqrt (n : ℝ)) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
      conv_lhs => rw [hnn, Real.log_pow]
      norm_num
    linarith
  have hcrit : c * MeanHd Bool weights G 1 * Real.log (n : ℝ) < 1 := by
    rw [hmean]
    have hsqrt_gt : 4 * c * c' < Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * c * c')]
      exact Real.sqrt_lt_sqrt (by positivity) hn4cc'
    have h1 : 4 * c * c' * Real.sqrt (n : ℝ) < (n : ℝ) := by
      calc 4 * c * c' * Real.sqrt (n : ℝ)
          < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have h2 : c * (2 * c') * Real.log (n : ℝ) < (n : ℝ) := by
      calc c * (2 * c') * Real.log (n : ℝ)
          < c * (2 * c') * (2 * Real.sqrt (n : ℝ)) := by gcongr
        _ = 4 * c * c' * Real.sqrt (n : ℝ) := by ring
        _ < (n : ℝ) := h1
    calc c * (2 * c' / (n : ℝ)) * Real.log (n : ℝ)
        = (c * (2 * c') * Real.log (n : ℝ)) / (n : ℝ) := by ring
      _ < (n : ℝ) / (n : ℝ) := by gcongr
      _ = 1 := div_self hn_pos.ne'
  have hno_false : ¬ (c * MeanHd Bool weights G 1 * Real.log (n : ℝ) < Hd (G false) 1) := by
    rw [hfalse, hmean]
    have : 0 < c * q * Real.log (n : ℝ) := by
      have : 0 < Real.log (n : ℝ) := by linarith
      positivity
    linarith
  have htail : TailHd Bool weights G 1 c = q := by
    simp only [TailHd, Fintype.sum_bool, htrue, if_pos hcrit, if_neg hno_false, add_zero]
    rfl
  rw [htail] at hbound
  have hq_gt : c' / (n : ℝ) < q := by
    dsimp [q]
    have : c' < 2 * c' := by linarith
    exact div_lt_div_of_pos_right this hn_pos
  linarith
