import OMAStatements.S_mo_484024
import Mathlib

private lemma card_small_le (n : ℕ) (A₀ : Finset ℕ) (hA₀ : ∀ p ∈ A₀, 1 ≤ p) :
    ((A₀.filter (fun x : ℕ => (x : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4))).card : ℝ) ≤
      (n : ℝ) ^ ((3 : ℝ) / 4) := by
  let m : ℕ := Nat.floor ((n : ℝ) ^ ((3 : ℝ) / 4))
  have hsub : A₀.filter (fun x : ℕ => (x : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4)) ⊆ Finset.Icc 1 m := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_Icc]
    exact ⟨hA₀ x hx.1, Nat.le_floor hx.2⟩
  have hcard : (A₀.filter (fun x : ℕ => (x : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4))).card ≤ m := by
    calc (A₀.filter (fun x : ℕ => (x : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4))).card
        ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by simp
  calc ((A₀.filter (fun x : ℕ => (x : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4))).card : ℝ)
      ≤ (m : ℝ) := by exact_mod_cast hcard
    _ ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Nat.floor_le (by positivity)

private lemma sum_log_large_ge (n : ℕ) (hn : 2 ≤ n) (α₀ : ℝ)
    (A₀ : Finset ℕ) (hA₀ : ∀ p ∈ A₀, 1 ≤ p)
    (hcard : α₀ * (n : ℝ) / Real.log n ≤ (A₀.card : ℝ)) :
    (3 / 4 : ℝ) * α₀ * n - (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log n ≤
      ∑ x ∈ A₀.filter (fun x : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4) < (x : ℝ)), Real.log x := by
  set S := A₀.filter (fun x : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4) < (x : ℝ))
  set T := A₀.filter (fun x : ℕ => (x : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4))
  have hpart : T.card + S.card = A₀.card := by
    have hdisj : Disjoint T S := by
      rw [Finset.disjoint_left]
      intro x hxT hxS
      rw [Finset.mem_filter] at hxT hxS
      linarith
    have hunion : T ∪ S = A₀ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, T, S]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases le_or_gt (x : ℝ) ((n : ℝ) ^ ((3 : ℝ) / 4)) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hT_le : (T.card : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := card_small_le n A₀ hA₀
  have hS_ge : α₀ * (n : ℝ) / Real.log n - (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (S.card : ℝ) := by
    have hpartR : (T.card : ℝ) + (S.card : ℝ) = (A₀.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_ne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog_pos
  have hterm : ∀ x ∈ S, (3 / 4 : ℝ) * Real.log n ≤ Real.log (x : ℝ) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hn_pos _
    rw [← Real.log_rpow hn_pos ((3 : ℝ) / 4)]
    exact Real.log_le_log hrpow_pos (le_of_lt hx.2)
  have hsum_ge : (S.card : ℝ) * ((3 / 4 : ℝ) * Real.log n) ≤ ∑ x ∈ S, Real.log (x : ℝ) := by
    calc (S.card : ℝ) * ((3 / 4 : ℝ) * Real.log n)
        = ∑ _x ∈ S, ((3 / 4 : ℝ) * Real.log n) := by simp
      _ ≤ ∑ x ∈ S, Real.log (x : ℝ) := Finset.sum_le_sum hterm
  have hmul : (α₀ * (n : ℝ) / Real.log n - (n : ℝ) ^ ((3 : ℝ) / 4)) * ((3 / 4 : ℝ) * Real.log n) ≤
      (S.card : ℝ) * ((3 / 4 : ℝ) * Real.log n) := by
    nlinarith
  have heq : (α₀ * (n : ℝ) / Real.log n - (n : ℝ) ^ ((3 : ℝ) / 4)) * ((3 / 4 : ℝ) * Real.log n) =
      (3 / 4 : ℝ) * α₀ * n - (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log n := by
    field_simp
  linarith

private lemma eventually_bound (α₀ : ℝ) (hα₀ : 0 < α₀) (W : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop,
      2 ≤ n ∧
      (W : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 4) ∧
      (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log n ≤ (1 / 4 : ℝ) * α₀ * n := by
  let N : ℕ := max 2 (max ((W + 1) ^ 4) (Nat.ceil ((24 / α₀) ^ 8) + 1))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnW : (W + 1) ^ 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnα : Nat.ceil ((24 / α₀) ^ 8) + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨hn2, ?_, ?_⟩
  · have hW1 : ((W + 1 : ℝ) ^ (4 : ℝ)) ≤ (n : ℝ) := by
      have : ((W + 1 : ℕ) : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast hnW
      simpa [Real.rpow_natCast] using this
    have hpow : ((W + 1 : ℝ) ^ (4 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hW1 (by norm_num)
    have hsimp : ((W + 1 : ℝ) ^ (4 : ℝ)) ^ ((3 : ℝ) / 4) = (W + 1 : ℝ) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [hsimp] at hpow
    have hW_lt : (W : ℝ) < (W + 1 : ℝ) ^ (3 : ℝ) := by
      have h1 : (W + 1 : ℝ) ^ (3 : ℝ) = (W + 1 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      rw [h1]
      have h2 : (W + 1 : ℝ) ^ (3 : ℕ) = (W + 1 : ℝ) * (W + 1 : ℝ) * (W + 1 : ℝ) := by ring
      rw [h2]
      nlinarith [show (0 : ℝ) ≤ (W : ℝ) by positivity]
    linarith
  · have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8 : ℝ) :=
      Real.log_le_rpow_div (le_of_lt hn_pos) (by norm_num)
    have hstep1 : (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ) ≤
        6 * (n : ℝ) ^ ((7 : ℝ) / 8) := by
      have hr : (n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 8) = (n : ℝ) ^ ((7 : ℝ) / 8) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
      have hpos : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      calc (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log (n : ℝ)
          ≤ (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * ((n : ℝ) ^ ((1 : ℝ) / 8) / (1 / 8 : ℝ)) := by
            gcongr
        _ = 6 * ((n : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
        _ = 6 * (n : ℝ) ^ ((7 : ℝ) / 8) := by rw [hr]
    have h24 : (24 / α₀) ^ (8 : ℝ) ≤ (n : ℝ) := by
      have hc : (24 / α₀) ^ (8 : ℕ) ≤ (Nat.ceil ((24 / α₀) ^ 8) : ℝ) := Nat.le_ceil _
      have hn' : (Nat.ceil ((24 / α₀) ^ 8) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil ((24 / α₀) ^ 8) ≤ n by omega)
      have h8 : (24 / α₀) ^ (8 : ℝ) = (24 / α₀) ^ (8 : ℕ) := Real.rpow_natCast _ 8
      rw [h8]
      exact le_trans hc hn'
    have hroot : 24 / α₀ ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 : ((24 / α₀) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) :=
        Real.rpow_le_rpow (by positivity) h24 (by norm_num)
      have h2 : ((24 / α₀) ^ (8 : ℝ)) ^ ((1 : ℝ) / 8) = 24 / α₀ := by
        rw [← Real.rpow_mul (by positivity)]
        norm_num
      linarith
    have hstep2 : 6 * (n : ℝ) ^ ((7 : ℝ) / 8) ≤ (1 / 4 : ℝ) * α₀ * (n : ℝ) := by
      have hmul : (1 / 4 : ℝ) * α₀ * (n : ℝ) ^ ((7 : ℝ) / 8) * (24 / α₀) ≤
          (1 / 4 : ℝ) * α₀ * (n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) := by
        have hpos : 0 ≤ (1 / 4 : ℝ) * α₀ * (n : ℝ) ^ ((7 : ℝ) / 8) := by positivity
        nlinarith
      have hlhs : (1 / 4 : ℝ) * α₀ * (n : ℝ) ^ ((7 : ℝ) / 8) * (24 / α₀) =
          6 * (n : ℝ) ^ ((7 : ℝ) / 8) := by
        field_simp
        ring
      have hrhs : (1 / 4 : ℝ) * α₀ * (n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) =
          (1 / 4 : ℝ) * α₀ * (n : ℝ) := by
        have hr : (n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]
          norm_num
        calc (1 / 4 : ℝ) * α₀ * (n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8)
            = (1 / 4 : ℝ) * α₀ * ((n : ℝ) ^ ((7 : ℝ) / 8) * (n : ℝ) ^ ((1 : ℝ) / 8)) := by ring
          _ = (1 / 4 : ℝ) * α₀ * (n : ℝ) := by rw [hr]
      linarith
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_484024.main := by
  intro α₀ hα₀ W hW
  filter_upwards [eventually_bound α₀ hα₀ W] with n ⟨hn2, hWn, herr⟩
  intro A₀ hA₀ hcard
  have hA₀_one : ∀ p ∈ A₀, 1 ≤ p := fun p hp => (hA₀ p hp).1.one_le
  set S := A₀.filter (fun x : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4) < (x : ℝ))
  have hS_ge : (3 / 4 : ℝ) * α₀ * n - (3 / 4 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 4) * Real.log n ≤
      ∑ x ∈ S, Real.log (x : ℝ) :=
    sum_log_large_ge n hn2 α₀ A₀ hA₀_one hcard
  have hlog_nonneg : ∀ x ∈ A₀, (0 : ℝ) ≤ Real.log (x : ℝ) := by
    intro x hx
    exact Real.log_nonneg (by exact_mod_cast hA₀_one x hx)
  have hS_le_A₀ : ∑ x ∈ S, Real.log (x : ℝ) ≤ ∑ x ∈ A₀, Real.log (x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => hlog_nonneg x hx)
  have hS_half : α₀ * n / 2 ≤ ∑ x ∈ S, Real.log (x : ℝ) := by linarith
  refine ⟨by linarith, by linarith, ?_⟩
  set R := (Finset.range W).filter (fun b => Nat.Coprime b W)
  have hR_card : R.card = Nat.totient W := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext b
    simp [R, Nat.coprime_comm]
  have hφ_pos : 0 < Nat.totient W := Nat.totient_pos.mpr (by omega)
  have hR_nonempty : R.Nonempty := Finset.card_pos.mp (by omega)
  have hmaps : ∀ x ∈ S, x % W ∈ R := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt x (by omega), ?_⟩
    have hprime : Nat.Prime x := (hA₀ x hx.1).1
    have hWx : W < x := by
      have : (W : ℝ) < (x : ℝ) := lt_trans hWn hx.2
      exact_mod_cast this
    have hndvd : ¬ x ∣ W := fun hdvd => by
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hcop : Nat.Coprime x W := (hprime.coprime_iff_not_dvd).mpr hndvd
    rw [Nat.Coprime, ← Nat.gcd_rec]
    exact hcop.symm
  have hnsmul : R.card • (α₀ * n / (2 * (Nat.totient W : ℝ))) ≤ ∑ x ∈ S, Real.log (x : ℝ) := by
    rw [hR_card, nsmul_eq_mul]
    have hφ_ne : (Nat.totient W : ℝ) ≠ 0 := by positivity
    have heq : (Nat.totient W : ℝ) * (α₀ * n / (2 * (Nat.totient W : ℝ))) = α₀ * n / 2 := by
      field_simp
    linarith
  obtain ⟨b, hbR, hb_le⟩ :=
    Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum hmaps hR_nonempty hnsmul
  rw [Finset.mem_filter] at hbR
  refine ⟨b, hbR.1, hbR.2, ?_⟩
  have hsub : S.filter (fun x => x % W = b) ⊆ A₀.filter (fun x => x ≡ b [MOD W]) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_filter]
    refine ⟨(Finset.mem_filter.mp hx.1).1, ?_⟩
    show x % W = b % W
    rw [hx.2, Nat.mod_eq_of_lt (Finset.mem_range.mp hbR.1)]
  have hsum_le : ∑ x ∈ S.filter (fun x => x % W = b), Real.log (x : ℝ) ≤
      ∑ x ∈ A₀.filter (fun x => x ≡ b [MOD W]), Real.log (x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x hx _ =>
      hlog_nonneg x (Finset.mem_filter.mp hx).1)
  linarith
