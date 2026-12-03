import OMAStatements.S_oeis_a340874

open OMA.S_oeis_a340874

private def S : Finset ℕ := {0, 4, 10, 22, 24, 30, 34, 36, 42}

private def H : Finset ℕ :=
  {0, 4, 10, 22, 24, 30, 34, 36, 42,
   1763580, 4408950,
   9129120, 7987980, 6276270, 4564560, 3423420, 2852850, 1711710, 1141140}

private lemma H_admissible : ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ h ∈ H, h % p ≠ r := by
  intro p hp
  by_cases hp23 : p < 23
  · have hsmall : ∀ q ∈ Finset.range 23, q.Prime →
        ∃ r ∈ Finset.range q, ∀ h ∈ H, h % q ≠ r := by decide
    obtain ⟨r, hr, hnr⟩ := hsmall p (Finset.mem_range.mpr hp23) hp
    exact ⟨r, Finset.mem_range.mp hr, hnr⟩
  · push Not at hp23
    have hcard_H : H.card ≤ 19 := by decide
    have hcard_img : (H.image (· % p)).card < (Finset.range p).card := by
      calc (H.image (· % p)).card ≤ H.card := Finset.card_image_le
        _ ≤ 19 := hcard_H
        _ < p := by omega
        _ = (Finset.range p).card := (Finset.card_range p).symm
    have hne : (Finset.range p \ H.image (· % p)).Nonempty :=
      Finset.nonempty_of_ne_empty fun he => by
        have hsub : Finset.range p ⊆ H.image (· % p) := Finset.sdiff_eq_empty_iff_subset.mp he
        have := Finset.card_le_card hsub
        omega
    obtain ⟨r, hr⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] at hr
    refine ⟨r, hr.1, fun h hh heq => hr.2 ⟨h, hh, heq⟩⟩

private lemma mod_ne_of_prime_add {x h p : ℕ} (hp : p.Prime) (hxp : p < x) (hpr : (x + h).Prime) :
    (x + h) % p ≠ 0 := by
  intro h0
  rcases hpr.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h0) with h1 | heq
  · exact hp.ne_one h1
  · omega

private lemma eq_of_not_in_range (p r : ℕ)
    (hsub : ∀ y ∈ Finset.range p, y ≠ r → ∃ h ∈ H, (y + h % p) % p = 0)
    {x : ℕ} (hp : 0 < p) (hx : ∀ h ∈ H, (x % p + h % p) % p ≠ 0) :
    x % p = r := by
  by_contra hne
  obtain ⟨h, hh, h0⟩ := hsub (x % p) (Finset.mem_range.mpr (Nat.mod_lt x hp)) hne
  exact hx h hh h0

private lemma no_prime_in_S_complement {x : ℕ} (hx_gt_42 : 42 < x)
    (hxH : ∀ h ∈ H, (x + h).Prime) :
    ∀ d ≤ 42, d ∉ S → ¬ (x + d).Prime := by
  have hx_mod_all (p : ℕ) (hp : p.Prime) (hp42 : p ≤ 42) :
      ∀ h ∈ H, (x % p + h % p) % p ≠ 0 := fun h hh => by
    rw [← Nat.add_mod]
    exact mod_ne_of_prime_add hp (lt_of_le_of_lt hp42 hx_gt_42) (hxH h hh)
  have hx2 : x % 2 = 1 :=
    eq_of_not_in_range 2 1 (by decide) (by decide) (hx_mod_all 2 (by decide) (by decide))
  have hx3 : x % 3 = 1 :=
    eq_of_not_in_range 3 1 (by decide) (by decide) (hx_mod_all 3 (by decide) (by decide))
  have hx5 : x % 5 = 2 :=
    eq_of_not_in_range 5 2 (by decide) (by decide) (hx_mod_all 5 (by decide) (by decide))
  have hx7 : x % 7 = 2 :=
    eq_of_not_in_range 7 2 (by decide) (by decide) (hx_mod_all 7 (by decide) (by decide))
  have hx11 : x % 11 = 5 :=
    eq_of_not_in_range 11 5 (by decide) (by decide) (hx_mod_all 11 (by decide) (by decide))
  have hx17 : x % 17 = 1 :=
    eq_of_not_in_range 17 1 (by decide) (by decide) (hx_mod_all 17 (by decide) (by decide))
  have hcover : ∀ d ∈ Finset.range 43, d ∉ S →
      d % 2 = 1 ∨ d % 3 = 2 ∨ d % 5 = 3 ∨ d % 7 = 5 ∨ d % 11 = 6 ∨ d % 17 = 16 := by
    decide
  intro d hd hdS hy
  have hnot_dvd (p : ℕ) (hp : p.Prime) (hp42 : p ≤ 42) : (x + d) % p ≠ 0 :=
    mod_ne_of_prime_add hp (lt_of_le_of_lt hp42 hx_gt_42) hy
  rcases hcover d (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hdS with h | h | h | h | h | h
  · exact hnot_dvd 2 (by decide) (by decide) (by rw [Nat.add_mod, hx2, h])
  · exact hnot_dvd 3 (by decide) (by decide) (by rw [Nat.add_mod, hx3, h])
  · exact hnot_dvd 5 (by decide) (by decide) (by rw [Nat.add_mod, hx5, h])
  · exact hnot_dvd 7 (by decide) (by decide) (by rw [Nat.add_mod, hx7, h])
  · exact hnot_dvd 11 (by decide) (by decide) (by rw [Nat.add_mod, hx11, h])
  · exact hnot_dvd 17 (by decide) (by decide) (by rw [Nat.add_mod, hx17, h])

private lemma gap_no_prime {x : ℕ} (hno : ∀ d ≤ 42, d ∉ S → ¬ (x + d).Prime)
    (a b : ℕ) (hb : b ≤ 42) (hnotS : ∀ d ∈ Finset.Ioo a b, d ∉ S) :
    ∀ y, x + a < y → y < x + b → ¬ y.Prime := by
  intro y hya hyb
  have hy_eq : y = x + (y - x) := by omega
  rw [hy_eq]
  exact hno (y - x) (by omega) (hnotS (y - x) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩))

private lemma nth_prime_succ_eq {p q m : ℕ}
    (hm : Nat.nth Nat.Prime m = p) (hq : q.Prime) (hpq : p < q)
    (hno : ∀ y, p < y → y < q → ¬ y.Prime) :
    Nat.nth Nat.Prime (m + 1) = q := by
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp_lt : p < Nat.nth Nat.Prime (m + 1) := by
    rw [← hm]
    exact hmono (Nat.lt_succ_self m)
  have hpr : (Nat.nth Nat.Prime (m + 1)).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m + 1)
  have hq_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hm_lt : m < Nat.count Nat.Prime q := by
    by_contra hle
    push Not at hle
    have := hmono.monotone hle
    rw [hm, hq_eq] at this
    omega
  have hle_q : Nat.nth Nat.Prime (m + 1) ≤ q := by
    rw [← hq_eq]
    exact hmono.monotone hm_lt
  by_contra hne
  exact hno _ hp_lt (lt_of_le_of_ne hle_q hne) hpr

private lemma pattern_det (x : ℕ) : (pattern x).det = (12 : ℤ) ^ 2 := by
  simp [pattern, Matrix.det_fin_three]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a340874.main := by
  refine ⟨fun hpt => ?_, fun k x hk hmat => ?_⟩
  · rw [Set.infinite_iff_exists_gt]
    intro B
    obtain ⟨x, hxB, hxH⟩ := hpt H H_admissible (max (Nat.nth Nat.Prime B) 42)
    have hx_gt_nth : Nat.nth Nat.Prime B < x := lt_of_le_of_lt (le_max_left _ _) hxB
    have hx_gt_42 : 42 < x := lt_of_le_of_lt (le_max_right _ _) hxB
    have hno := no_prime_in_S_complement hx_gt_42 hxH
    let m := Nat.count Nat.Prime x
    have hm0 : Nat.nth Nat.Prime m = x := Nat.nth_count (hxH 0 (by decide))
    have hm1 : Nat.nth Nat.Prime (m + 1) = x + 4 :=
      nth_prime_succ_eq hm0 (hxH 4 (by decide)) (by omega)
        (gap_no_prime hno 0 4 (by decide) (by decide))
    have hm2 : Nat.nth Nat.Prime (m + 2) = x + 10 :=
      nth_prime_succ_eq hm1 (hxH 10 (by decide)) (by omega)
        (gap_no_prime hno 4 10 (by decide) (by decide))
    have hm3 : Nat.nth Nat.Prime (m + 3) = x + 22 :=
      nth_prime_succ_eq hm2 (hxH 22 (by decide)) (by omega)
        (gap_no_prime hno 10 22 (by decide) (by decide))
    have hm4 : Nat.nth Nat.Prime (m + 4) = x + 24 :=
      nth_prime_succ_eq hm3 (hxH 24 (by decide)) (by omega)
        (gap_no_prime hno 22 24 (by decide) (by decide))
    have hm5 : Nat.nth Nat.Prime (m + 5) = x + 30 :=
      nth_prime_succ_eq hm4 (hxH 30 (by decide)) (by omega)
        (gap_no_prime hno 24 30 (by decide) (by decide))
    have hm6 : Nat.nth Nat.Prime (m + 6) = x + 34 :=
      nth_prime_succ_eq hm5 (hxH 34 (by decide)) (by omega)
        (gap_no_prime hno 30 34 (by decide) (by decide))
    have hm7 : Nat.nth Nat.Prime (m + 7) = x + 36 :=
      nth_prime_succ_eq hm6 (hxH 36 (by decide)) (by omega)
        (gap_no_prime hno 34 36 (by decide) (by decide))
    have hm8 : Nat.nth Nat.Prime (m + 8) = x + 42 :=
      nth_prime_succ_eq hm7 (hxH 42 (by decide)) (by omega)
        (gap_no_prime hno 36 42 (by decide) (by decide))
    have hB_lt_m : B < m := by
      have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
      by_contra hle
      push Not at hle
      have hle' : Nat.nth Nat.Prime m ≤ Nat.nth Nat.Prime B := hmono.monotone hle
      rw [hm0] at hle'
      exact absurd hle' (not_le_of_gt hx_gt_nth)
    refine ⟨m + 1, ⟨Nat.succ_pos m, x, ?_⟩, by omega⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [primeMatrix, pattern, hm0, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8]
  · rw [hmat]
    exact pattern_det x
