import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3

/-!
# Progression Square-Sieve Bound (`Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R3.H1`)

Unconditional union-bound and telescoping square-sieve proof of `H1`.
-/

open Finset
open scoped Classical BigOperators

private lemma sum_Ioc_inv_sub_le (B R : ℕ) (hB : 0 < B) :
    ∑ p ∈ Ioc B R, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) ≤ 1 / (B : ℚ) := by
  induction R with
  | zero =>
    simp
  | succ R ih =>
    by_cases hBR : B ≤ R
    · rw [Finset.sum_Ioc_succ_top hBR]
      have htele : ∀ n, B ≤ n →
          ∑ p ∈ Ioc B n, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) =
            1 / (B : ℚ) - 1 / (n : ℚ) := by
        intro n
        induction n with
        | zero =>
          intro h
          omega
        | succ n ihn =>
          intro h
          by_cases hBn : B ≤ n
          · rw [Finset.sum_Ioc_succ_top hBn, ihn hBn]
            simp only [Nat.add_sub_cancel]
            ring
          · have hEq : n + 1 = B := by omega
            rw [hEq, Finset.Ioc_self, Finset.sum_empty, sub_self]
      rw [htele R hBR]
      simp only [Nat.add_sub_cancel]
      have hpos : (0 : ℚ) ≤ 1 / ((R + 1 : ℕ) : ℚ) := by positivity
      linarith
    · have hEmpty : Ioc B (R + 1) = ∅ := by
        ext x
        simp only [mem_Ioc, notMem_empty, iff_false]
        omega
      rw [hEmpty, Finset.sum_empty]
      positivity

private lemma sum_div_sq_le_div (B R T : ℕ) (hB : 2 ≤ B) :
    ∑ p ∈ (Ioc B R).filter Nat.Prime, T / p ^ 2 ≤ T / B := by
  have hBpos : 0 < B := by omega
  rw [Nat.le_div_iff_mul_le hBpos]
  have hsub : ∑ p ∈ (Ioc B R).filter Nat.Prime, T / p ^ 2 ≤
      ∑ p ∈ Ioc B R, T / p ^ 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  refine (Nat.mul_le_mul_right B hsub).trans ?_
  have hq : ((∑ p ∈ Ioc B R, T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (B : ℚ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Ioc B R,
        ((T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) * ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) := by
      intro p hp
      have hpB : B < p := (mem_Ioc.mp hp).1
      have hp1 : 1 ≤ p := by omega
      have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
      have hpm1_pos : (0 : ℚ) < ((p - 1 : ℕ) : ℚ) := by
        have : 0 < p - 1 := by omega
        exact Nat.cast_pos.mpr this
      have hdiv : ((T / p ^ 2 : ℕ) : ℚ) ≤ (T : ℚ) / (p : ℚ) ^ 2 := by
        rw [le_div_iff₀ (pow_pos hp_pos 2)]
        exact_mod_cast Nat.div_mul_le_self T (p ^ 2)
      have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp1
      have hdiff : (1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ) =
          1 / (((p - 1 : ℕ) : ℚ) * (p : ℚ)) := by
        rw [div_sub_div _ _ hpm1_pos.ne' hp_pos.ne', one_mul, mul_one, hcast]
        ring
      rw [hdiff, mul_one_div]
      refine hdiv.trans ?_
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg T) (mul_pos hpm1_pos hp_pos)
      rw [hcast, sq]
      nlinarith
    calc
      ∑ p ∈ Ioc B R, ((T / p ^ 2 : ℕ) : ℚ)
          ≤ ∑ p ∈ Ioc B R, (T : ℚ) * ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) :=
        Finset.sum_le_sum hterm
      _ = (T : ℚ) * ∑ p ∈ Ioc B R, ((1 : ℚ) / ((p - 1 : ℕ) : ℚ) - 1 / (p : ℚ)) := by
        rw [← Finset.mul_sum]
      _ ≤ (T : ℚ) * (1 / (B : ℚ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sub_le B R hBpos) (Nat.cast_nonneg T)
      _ = (T : ℚ) / (B : ℚ) := by ring
  have hBposq : (0 : ℚ) < (B : ℚ) := Nat.cast_pos.mpr hBpos
  have hmulq : ((∑ p ∈ Ioc B R, T / p ^ 2 : ℕ) : ℚ) * (B : ℚ) ≤ (T : ℚ) :=
    (le_div_iff₀ hBposq).mp hq
  exact_mod_cast hmulq

private lemma card_progression_sq_le {m B T i p : ℕ} (hB : 2 * m + 2 ≤ B) (hi : i ≤ m)
    (hp : p.Prime) (hpB : B < p) :
    ((Finset.range T).filter (fun t =>
      p ^ 2 ∣ (B.factorial ^ (m + 1) * (t + 1) - 1) - i)).card ≤ T / p ^ 2 + 1 := by
  let M := B.factorial ^ (m + 1)
  have hM : 2 * m + 2 ≤ M :=
    hB.trans ((Nat.self_le_factorial B).trans (Nat.le_self_pow (Nat.succ_ne_zero m) _))
  have hcop : Nat.Coprime (p ^ 2) M := by
    have hndvd : ¬ p ∣ B.factorial := fun hd => by
      have := (hp.dvd_factorial).mp hd
      omega
    exact (hp.coprime_iff_not_dvd.mpr hndvd).pow 2 (m + 1)
  have hinj : Set.InjOn (fun t => t / p ^ 2)
      (((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)) : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    dsimp only at heq
    have h₁ : p ^ 2 ∣ (M * (t₁ + 1) - 1) - i := (mem_filter.mp ht₁).2
    have h₂ : p ^ 2 ∣ (M * (t₂ + 1) - 1) - i := (mem_filter.mp ht₂).2
    have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
    rcases le_total t₁ t₂ with hle | hle
    · have hsub : p ^ 2 ∣ M * (t₂ - t₁) := by
        have h := Nat.dvd_sub h₂ h₁
        have hM1 : M ≤ M * (t₁ + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t₁)
        have hMt : M * t₁ ≤ M * t₂ := Nat.mul_le_mul_left M hle
        have heq_sub : ((M * (t₂ + 1) - 1) - i) - ((M * (t₁ + 1) - 1) - i) = M * (t₂ - t₁) := by
          rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, mul_one]
          omega
        rwa [heq_sub] at h
      have hdvd : p ^ 2 ∣ t₂ - t₁ := hcop.dvd_of_dvd_mul_left hsub
      have hlt : t₂ - t₁ < p ^ 2 := by
        have h1 : p ^ 2 * (t₂ / p ^ 2) ≤ t₁ := by
          rw [← heq]
          exact Nat.mul_div_le t₁ (p ^ 2)
        have h2 := Nat.div_add_mod t₂ (p ^ 2)
        have hm2 := Nat.mod_lt t₂ hp2_pos
        omega
      have hzero : t₂ - t₁ = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
        omega
      omega
    · have hsub : p ^ 2 ∣ M * (t₁ - t₂) := by
        have h := Nat.dvd_sub h₁ h₂
        have hM2 : M ≤ M * (t₂ + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t₂)
        have hMt : M * t₂ ≤ M * t₁ := Nat.mul_le_mul_left M hle
        have heq_sub : ((M * (t₁ + 1) - 1) - i) - ((M * (t₂ + 1) - 1) - i) = M * (t₁ - t₂) := by
          rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, mul_one]
          omega
        rwa [heq_sub] at h
      have hdvd : p ^ 2 ∣ t₁ - t₂ := hcop.dvd_of_dvd_mul_left hsub
      have hlt : t₁ - t₂ < p ^ 2 := by
        have h2 : p ^ 2 * (t₁ / p ^ 2) ≤ t₂ := by
          rw [heq]
          exact Nat.mul_div_le t₂ (p ^ 2)
        have h1 := Nat.div_add_mod t₁ (p ^ 2)
        have hm1 := Nat.mod_lt t₁ hp2_pos
        omega
      have hzero : t₁ - t₂ = 0 := by
        by_contra hne
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
        omega
      omega
  have hmaps : Set.MapsTo (fun t => t / p ^ 2)
      (((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)) : Set ℕ)
      ((Finset.range (T / p ^ 2 + 1)) : Set ℕ) := by
    intro t ht
    have htT : t < T := mem_range.mp (mem_filter.mp ht).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right htT.le))
  simpa using Finset.card_le_card_of_injOn (fun t => t / p ^ 2) hmaps hinj

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R3.H1 := by
  intro m B T hB
  dsimp only
  let M := B.factorial ^ (m + 1)
  let R := Nat.sqrt (M * T)
  let P := (Ioc B R).filter Nat.Prime
  have hM : 2 * m + 2 ≤ M :=
    hB.trans ((Nat.self_le_factorial B).trans (Nat.le_self_pow (Nat.succ_ne_zero m) _))
  have hsub_i :
      (Finset.range T).filter (fun t =>
        ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i) ⊆
      (Finset.range (m + 1)).biUnion (fun i =>
        P.biUnion (fun p =>
          (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))) := by
    intro t ht
    obtain ⟨htT, p, hp, hpB, i, hi, hdvd⟩ := mem_filter.mp ht
    have ht_lt : t < T := mem_range.mp htT
    have hM1 : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hpos : 0 < (M * (t + 1) - 1) - i := by omega
    have hp2_le : p ^ 2 ≤ M * T := by
      have h1 : p ^ 2 ≤ (M * (t + 1) - 1) - i := Nat.le_of_dvd hpos hdvd
      have h2 : (M * (t + 1) - 1) - i ≤ M * (t + 1) := by omega
      have h3 : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M ht_lt
      exact h1.trans (h2.trans h3)
    have hpR : p ≤ R := Nat.le_sqrt.mpr (by simpa [sq] using hp2_le)
    refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), ?_⟩
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB, hpR⟩, hp⟩, ?_⟩
    exact mem_filter.mpr ⟨htT, hdvd⟩
  calc
    ((Finset.range T).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ i ≤ m, p ^ 2 ∣ (M * (t + 1) - 1) - i)).card
        ≤ ((Finset.range (m + 1)).biUnion (fun i =>
            P.biUnion (fun p =>
              (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)))).card :=
      card_le_card hsub_i
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          (P.biUnion (fun p =>
            (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card :=
      card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range (m + 1), (T / B + R + 1) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi_le : i ≤ m := by
        have := mem_range.mp hi
        omega
      calc
        (P.biUnion (fun p =>
            (Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i))).card
            ≤ ∑ p ∈ P,
                ((Finset.range T).filter (fun t => p ^ 2 ∣ (M * (t + 1) - 1) - i)).card :=
          card_biUnion_le
        _ ≤ ∑ p ∈ P, (T / p ^ 2 + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hpIoc, hpPrime⟩ := mem_filter.mp hp
          exact card_progression_sq_le hB hi_le hpPrime (mem_Ioc.mp hpIoc).1
        _ = (∑ p ∈ P, T / p ^ 2) + P.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ T / B + R + 1 := by
          have h1 : ∑ p ∈ P, T / p ^ 2 ≤ T / B := sum_div_sq_le_div B R T (by omega)
          have h2 : P.card ≤ R := by
            have h : P.card ≤ (Ioc B R).card := card_le_card (Finset.filter_subset Nat.Prime (Ioc B R))
            rw [Nat.card_Ioc] at h
            omega
          omega
    _ = (m + 1) * (T / B + R + 1) := by
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
