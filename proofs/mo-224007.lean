import OMAStatements.S_mo_224007
import Mathlib

open OMA.S_mo_224007

private def counterQ : QuadraticForm ℤ (Fin 2 → ℤ) :=
  QuadraticMap.weightedSumSquares ℤ ![1, -1]

private lemma counterQ_apply (x : Fin 2 → ℤ) :
    counterQ x = x 0 * x 0 - x 1 * x 1 := by
  simp [counterQ, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two]
  ring

private lemma counterQ_separatingLeft : counterQ.polarBilin.SeparatingLeft := by
  intro x hx
  ext i
  fin_cases i
  · have h0 := hx ![1, 0]
    simp only [QuadraticMap.polarBilin, LinearMap.mk₂_apply, QuadraticMap.polar, counterQ_apply,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    simp only [Pi.zero_apply]
    change x 0 = 0
    linarith
  · have h1 := hx ![0, 1]
    simp only [QuadraticMap.polarBilin, LinearMap.mk₂_apply, QuadraticMap.polar, counterQ_apply,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    simp only [Pi.zero_apply]
    change x 1 = 0
    linarith

private lemma counterQ_local (M : ℕ) (hM : 0 < M) :
    ∃ x : Fin 2 → ℤ,
      (∀ i, ((15 : ℕ) : ℤ) ∣ x i - (![4, 1] : Fin 2 → ℤ) i) ∧
      (M : ℤ) ∣ counterQ x ∧
      (∀ p : ℕ, p.Prime → ∃ i, ¬ ((p : ℤ) ∣ x i)) := by
  have hM0 : M ≠ 0 := Nat.ne_of_gt hM
  set A : ℕ := 3 ^ M.factorization 3
  set B : ℕ := M / 3 ^ M.factorization 3
  have hAB : A * B = M := Nat.ordProj_mul_ordCompl_eq_self M 3
  have hBpos : 0 < B := Nat.ordCompl_pos 3 hM0
  have hcop3B : Nat.Coprime 3 B := Nat.coprime_ordCompl (p := 3) (by decide) hM0
  have hcop3C : Nat.Coprime 3 (5 * B) :=
    Nat.Coprime.mul_right (by decide) hcop3B
  have hcop : Nat.Coprime (3 * A) (5 * B) := by
    change Nat.Coprime (3 * 3 ^ M.factorization 3) (5 * B)
    rw [← pow_succ']
    exact hcop3C.pow_left _
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hcop 1 (5 * B - 1)
  refine ⟨![(k : ℤ), 1], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (15 : ℤ) ∣ (k : ℤ) - 4
      have h3A_dvd : ((3 * A : ℕ) : ℤ) ∣ (k : ℤ) - 1 := by
        have h := (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk1.symm))
        simpa using h
      have h3_dvd : (3 : ℤ) ∣ (k : ℤ) - 1 :=
        dvd_trans (by exact ⟨(A : ℤ), by push_cast; ring⟩) h3A_dvd
      have h5B_dvd : ((5 * B : ℕ) : ℤ) ∣ (k : ℤ) + 1 := by
        have h := (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk2.symm))
        have hle : 1 ≤ 5 * B := by omega
        have hcast : ((5 * B - 1 : ℕ) : ℤ) = (5 * B : ℤ) - 1 := by omega
        rw [hcast] at h
        obtain ⟨t, ht⟩ := h
        refine ⟨t + 1, ?_⟩
        push_cast at ht ⊢
        linarith
      have h5_dvd : (5 : ℤ) ∣ (k : ℤ) + 1 :=
        dvd_trans (by exact ⟨(B : ℤ), by push_cast; ring⟩) h5B_dvd
      obtain ⟨u, hu⟩ := h3_dvd
      obtain ⟨v, hv⟩ := h5_dvd
      refine ⟨2 * v - u - 1, ?_⟩
      linarith
    · simp
  · rw [counterQ_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfact : (k : ℤ) * (k : ℤ) - 1 * 1 = ((k : ℤ) - 1) * ((k : ℤ) + 1) := by ring
    rw [hfact, ← hAB]
    push_cast
    have hA_dvd : (A : ℤ) ∣ (k : ℤ) - 1 := by
      have h := (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk1.symm))
      exact dvd_trans (⟨3, by push_cast; ring⟩ : (A : ℤ) ∣ ((3 * A : ℕ) : ℤ)) (by simpa using h)
    have hB_dvd : (B : ℤ) ∣ (k : ℤ) + 1 := by
      have h := (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hk2.symm))
      have hcast : ((5 * B - 1 : ℕ) : ℤ) = (5 * B : ℤ) - 1 := by omega
      rw [hcast] at h
      obtain ⟨t, ht⟩ := h
      refine ⟨5 * (t + 1), ?_⟩
      push_cast at ht
      linarith
    exact mul_dvd_mul hA_dvd hB_dvd
  · intro p hp
    refine ⟨1, ?_⟩
    simp only [Matrix.cons_val_one]
    intro hdvd
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using hdvd)
    exact hp.ne_one (Nat.dvd_one.mp hp1)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_224007.main) := by
  intro h
  have hlim := h 2 counterQ 15 ![4, 1]
    counterQ_separatingLeft
    ⟨![1, 0], by simp [counterQ_apply]⟩
    ⟨![0, 1], by simp [counterQ_apply]⟩
    ⟨![1, 1], by intro h0; have := congrFun h0 0; simp at this, by simp [counterQ_apply]⟩
    (by decide)
    counterQ_local
  have hempty : ∀ T : ℝ, zeroSetMod counterQ 15 ![4, 1] T = ∅ := by
    intro T
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, hQx⟩, hmod⟩
    rw [counterQ_apply] at hQx
    have h0 := hmod 0
    have h1 := hmod 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hfac : (x 0 - x 1) * (x 0 + x 1) = 0 := by linarith
    obtain ⟨a, ha⟩ := h0
    obtain ⟨b, hb⟩ := h1
    rcases mul_eq_zero.mp hfac with heq | heq <;> omega
  have hzero : (fun T : ℝ =>
      ((zeroSetMod counterQ 15 ![4, 1] T).ncard : ℝ) / ((zeroSet counterQ T).ncard : ℝ)) =
      fun _ => (0 : ℝ) := by
    ext T
    rw [hempty T, Set.ncard_empty]
    simp
  rw [hzero, Filter.liminf_const] at hlim
  exact lt_irrefl (0 : ℝ) hlim
