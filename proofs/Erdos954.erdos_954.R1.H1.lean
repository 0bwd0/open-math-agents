import OMAReductions.R_Erdos954_erdos_954_R1

-- Credit: @Oceanswave
/-! Stabilization and strict monotonicity of Rosen's sequence, universal lower bound
`x ≤ Erdos954.solutionCount x`, and pure-`ℕ` one-sided error bridge for `Erdos954.erdos_954.R1.H1`. -/

open Filter Asymptotics

private lemma rosenAux_stable : ∀ (k m i : ℕ), i ≤ k + 1 →
    Erdos954.rosenAux (k + m) i = Erdos954.rosenAux k i := by
  intro k m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro i hi
    change (if i = (k + m) + 2 then _ else Erdos954.rosenAux (k + m) i) = Erdos954.rosenAux k i
    rw [if_neg (by omega)]
    exact ih i hi

private lemma rosen_eq_rosenAux {k i : ℕ} (hi : i ≤ k + 1) :
    Erdos954.rosen i = Erdos954.rosenAux k i := by
  unfold Erdos954.rosen
  rcases le_or_gt i k with hik | hki
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hik
    exact (rosenAux_stable i d i (by omega)).symm
  · have hik : i = k + 1 := by omega
    subst hik
    have h1 := rosenAux_stable k 1 (k + 1) (by omega)
    exact h1

private lemma pairCount_congr_seq {a b : ℕ → ℕ} {m n : ℕ} (h : ∀ i ≤ m, a i = b i) :
    Erdos954.pairCount a m n = Erdos954.pairCount b m n := by
  unfold Erdos954.pairCount
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor <;> rintro ⟨⟨hi, hj⟩, h1, h2, h3⟩ <;>
    refine ⟨⟨hi, hj⟩, h1, h2, ?_⟩
  · rwa [← h i (by omega), ← h j (by omega)]
  · rwa [h i (by omega), h j (by omega)]

private lemma pairCount_mono_n (a : ℕ → ℕ) (m : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    Erdos954.pairCount a m n₁ ≤ Erdos954.pairCount a m n₂ := by
  unfold Erdos954.pairCount
  exact Finset.card_le_card fun ⟨i, j⟩ hp => by
    have h1 := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨h1.1, h1.2.1, h1.2.2.1, by omega⟩

private lemma pairCount_le_sq (a : ℕ → ℕ) (m n : ℕ) :
    Erdos954.pairCount a m n ≤ (m + 1) * (m + 1) := by
  unfold Erdos954.pairCount
  calc ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter _).card
      ≤ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).card := Finset.card_filter_le _ _
    _ = (m + 1) * (m + 1) := by simp

private lemma rosen_step_eq (k : ℕ) :
    Erdos954.rosen (k + 2) = sInf {n : ℕ | Erdos954.pairCount Erdos954.rosen (k + 1) n < n} := by
  have h1 : Erdos954.rosen (k + 2) = Erdos954.rosenAux (k + 1) (k + 2) :=
    rosen_eq_rosenAux (k := k + 1) (i := k + 2) (by omega)
  rw [h1]
  change (if k + 2 = k + 2 then sInf {n : ℕ | Erdos954.pairCount (Erdos954.rosenAux k) (k + 1) n < n}
    else _) = _
  rw [if_pos rfl]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  rw [pairCount_congr_seq (fun i hi => (rosen_eq_rosenAux (k := k) hi).symm)]

private lemma pairCount_step_add_one {k n : ℕ} (hk : 1 ≤ k) (hkn : Erdos954.rosen k ≤ n) :
    Erdos954.pairCount Erdos954.rosen (k - 1) n + 1 ≤ Erdos954.pairCount Erdos954.rosen k n := by
  unfold Erdos954.pairCount
  let S₁ := (Finset.range k ×ˢ Finset.range k).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ Erdos954.rosen p.1 + Erdos954.rosen p.2 ≤ n
  let S₂ := (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ Erdos954.rosen p.1 + Erdos954.rosen p.2 ≤ n
  have hsub : S₁ ⊆ S₂ := fun ⟨i, j⟩ hp => by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hmem : (0, k) ∈ S₂ := by
    simp only [S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega, hk, ?_⟩
    rw [Erdos954.rosen_zero, zero_add]
    exact hkn
  have hnotmem : (0, k) ∉ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hsub_ins : insert (0, k) S₁ ⊆ S₂ := Finset.insert_subset_iff.mpr ⟨hmem, hsub⟩
  have hcard : S₁.card + 1 = (insert (0, k) S₁).card := by
    rw [Finset.card_insert_of_notMem hnotmem]
  have hkm : k - 1 + 1 = k := by omega
  rw [hkm]
  exact hcard.le.trans (Finset.card_le_card hsub_ins)

private lemma rosen_strictMono : StrictMono Erdos954.rosen := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  cases k with
  | zero =>
    rw [Erdos954.rosen_zero, Erdos954.rosen_one]
    omega
  | succ k =>
    rw [rosen_step_eq k]
    have hne : {n : ℕ | Erdos954.pairCount Erdos954.rosen (k + 1) n < n}.Nonempty :=
      ⟨(k + 2) * (k + 2) + 1, by
        show Erdos954.pairCount Erdos954.rosen (k + 1) ((k + 2) * (k + 2) + 1) <
          (k + 2) * (k + 2) + 1
        have hsq := pairCount_le_sq Erdos954.rosen (k + 1) ((k + 2) * (k + 2) + 1)
        have hkk : (k + 1 + 1) * (k + 1 + 1) = (k + 2) * (k + 2) := by ring
        omega⟩
    have hge_all : ∀ n ∈ {n : ℕ | Erdos954.pairCount Erdos954.rosen (k + 1) n < n},
        Erdos954.rosen (k + 1) < n := by
      intro n hn
      simp only [Set.mem_ofPred_eq] at hn
      by_contra hle
      have hle' : n ≤ Erdos954.rosen (k + 1) := by omega
      cases k with
      | zero =>
        rw [Erdos954.rosen_one] at hle'
        have hn1 : n ≤ 1 := hle'
        interval_cases n
        · omega
        · have hmem : (0, 1) ∈ (Finset.range 2 ×ˢ Finset.range 2).filter
              (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ Erdos954.rosen p.1 + Erdos954.rosen p.2 ≤ 1) := by
            simp [Erdos954.rosen_zero, Erdos954.rosen_one]
          have hpos : 1 ≤ Erdos954.pairCount Erdos954.rosen 1 1 := Finset.card_pos.mpr ⟨(0, 1), hmem⟩
          simp only [zero_add] at hn
          omega
      | succ k =>
        change n ≤ Erdos954.rosen (k + 2) at hle'
        change Erdos954.pairCount Erdos954.rosen (k + 2) n < n at hn
        have hstep := rosen_step_eq k
        rcases eq_or_lt_of_le hle' with rfl | hlt
        · have hpos_rk : 1 ≤ Erdos954.rosen (k + 2) := by
            by_contra h0
            have hz : Erdos954.rosen (k + 2) = 0 := by omega
            have hne' : {m : ℕ | Erdos954.pairCount Erdos954.rosen (k + 1) m < m}.Nonempty :=
              ⟨(k + 2) * (k + 2) + 1, by
                show Erdos954.pairCount Erdos954.rosen (k + 1) ((k + 2) * (k + 2) + 1) <
                  (k + 2) * (k + 2) + 1
                have hsq := pairCount_le_sq Erdos954.rosen (k + 1) ((k + 2) * (k + 2) + 1)
                have hkk : (k + 1 + 1) * (k + 1 + 1) = (k + 2) * (k + 2) := by ring
                omega⟩
            have hmem0 := Nat.sInf_mem hne'
            rw [← hstep, hz] at hmem0
            simp only [Set.mem_ofPred_eq] at hmem0
            omega
          have hprev : Erdos954.rosen (k + 2) - 1 ≤
              Erdos954.pairCount Erdos954.rosen (k + 1) (Erdos954.rosen (k + 2) - 1) := by
            by_contra hlt_prev
            have hmem_prev : Erdos954.rosen (k + 2) - 1 ∈
                {m : ℕ | Erdos954.pairCount Erdos954.rosen (k + 1) m < m} := by
              simp only [Set.mem_ofPred_eq]; omega
            have hinf := Nat.sInf_le hmem_prev
            rw [← hstep] at hinf
            omega
          have hmono := pairCount_mono_n Erdos954.rosen (k + 1) (by omega : Erdos954.rosen (k + 2) - 1 ≤ Erdos954.rosen (k + 2))
          have hadd := pairCount_step_add_one (k := k + 2) (n := Erdos954.rosen (k + 2)) (by omega) le_rfl
          have hadd' : Erdos954.pairCount Erdos954.rosen (k + 1) (Erdos954.rosen (k + 2)) + 1 ≤
              Erdos954.pairCount Erdos954.rosen (k + 2) (Erdos954.rosen (k + 2)) := by
            simpa using hadd
          omega
        · have hnot : ¬ (Erdos954.pairCount Erdos954.rosen (k + 1) n < n) := by
            intro hlt_n
            have hinf : Erdos954.rosen (k + 2) ≤ n := by
              rw [hstep]
              exact Nat.sInf_le hlt_n
            omega
          have hmono_k : Erdos954.pairCount Erdos954.rosen (k + 1) n ≤
              Erdos954.pairCount Erdos954.rosen (k + 2) n := by
            unfold Erdos954.pairCount
            exact Finset.card_le_card fun ⟨i, j⟩ hp => by
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
              exact ⟨⟨by omega, by omega⟩, hp.2⟩
          omega
    have hmem := Nat.sInf_mem hne
    exact hge_all _ hmem

private lemma x_le_solutionCount (x : ℕ) : x ≤ Erdos954.solutionCount x := by
  by_cases hx0 : x = 0
  · subst hx0; exact Nat.zero_le _
  · by_contra hlt
    have hlt' : Erdos954.pairCount Erdos954.rosen x x < x := by
      simpa [Erdos954.solutionCount] using hlt
    have hstep := rosen_step_eq (x - 1)
    have hx1 : x - 1 + 1 = x := by omega
    have hx2 : x - 1 + 2 = x + 1 := by omega
    rw [hx1, hx2] at hstep
    have hle : Erdos954.rosen (x + 1) ≤ x := by
      rw [hstep]
      exact Nat.sInf_le hlt'
    have hge : x + 1 ≤ Erdos954.rosen (x + 1) := rosen_strictMono.id_le (x + 1)
    omega

theorem OMA.solution : OMA.R_Erdos954_erdos_954_R1.H1 := by
  intro h2 ε hε
  obtain ⟨m, hm⟩ := exists_nat_ge (max (1 / ε) 1)
  have hm1 : 1 ≤ m := by exact_mod_cast le_trans (le_max_right _ _) hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1m_le : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have h1 := (div_le_iff₀ hε).mp (le_trans (le_max_left _ _) hm)
    linarith
  obtain ⟨C, N₀, hN₀⟩ := h2 m hm1
  rw [Asymptotics.isBigO_iff]
  refine ⟨((C + 1 : ℕ) : ℝ), eventually_atTop.mpr ⟨max N₀ 1, fun x hx => ?_⟩⟩
  have hxN₀ : N₀ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hlow := x_le_solutionCount x
  have hnat := hN₀ x hxN₀
  have hpow_r : ((Erdos954.solutionCount x - x : ℕ) : ℝ) ^ (4 * m) ≤
      (((C + 1 : ℕ) : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 4 + 1 / (m : ℝ))) ^ (4 * m) := by
    have hC_ge1 : (1 : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ C + 1)
    have hC_pow : (C : ℝ) ≤ ((C + 1 : ℕ) : ℝ) ^ (4 * m) := by
      have h1 : (C : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : C ≤ C + 1)
      exact h1.trans (le_self_pow₀ hC_ge1 (by omega : 4 * m ≠ 0))
    have hx_pow : ((x : ℝ) ^ ((1 : ℝ) / 4 + 1 / (m : ℝ))) ^ (4 * m) = (x : ℝ) ^ (m + 4) := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ _) (4 * m), ← Real.rpow_mul (Nat.cast_nonneg x)]
      have hexp : ((1 : ℝ) / 4 + 1 / (m : ℝ)) * ((4 * m : ℕ) : ℝ) = ((m + 4 : ℕ) : ℝ) := by
        push_cast
        field_simp
      rw [hexp, Real.rpow_natCast]
    rw [mul_pow, hx_pow]
    have hnat_r : ((Erdos954.solutionCount x - x : ℕ) : ℝ) ^ (4 * m) ≤ (C : ℝ) * (x : ℝ) ^ (m + 4) := by
      exact_mod_cast hnat
    exact hnat_r.trans (mul_le_mul_of_nonneg_right hC_pow (by positivity))
  have hle_m : ((Erdos954.solutionCount x - x : ℕ) : ℝ) ≤
      ((C + 1 : ℕ) : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 4 + 1 / (m : ℝ)) := by
    by_contra hlt
    push Not at hlt
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by omega : 4 * m ≠ 0)
    linarith
  have hle_eps : (x : ℝ) ^ ((1 : ℝ) / 4 + 1 / (m : ℝ)) ≤ (x : ℝ) ^ ((1 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hx1) (by linarith)
  have hsub_eq : (Erdos954.solutionCount x : ℝ) - (x : ℝ) = ((Erdos954.solutionCount x - x : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlow]
  rw [hsub_eq, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _)]
  exact hle_m.trans (mul_le_mul_of_nonneg_left hle_eps (by positivity))
