import OMAStatements.S_mo_370259
import Mathlib

open OMA.S_mo_370259

private lemma coprime_pairs_lower_bound (M : ℕ) (hM : 1 ≤ M) :
    (M : ℝ) ^ 2 / 4 ≤
      (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => Nat.Coprime p.1 p.2)).card : ℝ) := by
  let U := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  let S := U.filter (fun p => Nat.Coprime p.1 p.2)
  let B := U.filter (fun p => ¬ Nat.Coprime p.1 p.2)
  have hUS : U.card = S.card + B.card :=
    (Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ => Nat.Coprime p.1 p.2)).symm
  have hU : U.card = M * M := by simp [U, Finset.card_product]
  have hB_sub : B ⊆ (Finset.Icc 2 M).biUnion (fun d =>
      (Finset.Icc 1 (M / d) ×ˢ Finset.Icc 1 (M / d)).image (fun q => (d * q.1, d * q.2))) := by
    intro ⟨a, b⟩ hp
    simp only [B, U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hnc⟩
    let d := Nat.gcd a b
    have hd2 : 2 ≤ d := by
      have hne1 : d ≠ 1 := hnc
      have hd0 : 0 < d := Nat.gcd_pos_of_pos_left b ha1
      omega
    have hdM : d ≤ M := le_trans (Nat.le_of_dvd ha1 (Nat.gcd_dvd_left a b)) haM
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
    refine ⟨d, ⟨hd2, hdM⟩, a / d, b / d, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd ha1 (Nat.gcd_dvd_left a b)) (by omega)
    · exact Nat.div_le_div_right haM
    · exact Nat.div_pos (Nat.le_of_dvd hb1 (Nat.gcd_dvd_right a b)) (by omega)
    · exact Nat.div_le_div_right hbM
    · exact Prod.ext (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b))
        (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b))
  have hB_card : (B.card : ℝ) ≤ (3 / 4 : ℝ) * (M : ℝ) ^ 2 := by
    have h1 : B.card ≤ ∑ d ∈ Finset.Icc 2 M, (M / d) ^ 2 := by
      calc B.card
          ≤ ((Finset.Icc 2 M).biUnion (fun d =>
              (Finset.Icc 1 (M / d) ×ˢ Finset.Icc 1 (M / d)).image
                (fun q => (d * q.1, d * q.2)))).card := Finset.card_le_card hB_sub
        _ ≤ ∑ d ∈ Finset.Icc 2 M,
              ((Finset.Icc 1 (M / d) ×ˢ Finset.Icc 1 (M / d)).image
                (fun q => (d * q.1, d * q.2))).card := Finset.card_biUnion_le
        _ ≤ ∑ d ∈ Finset.Icc 2 M, (Finset.Icc 1 (M / d) ×ˢ Finset.Icc 1 (M / d)).card :=
            Finset.sum_le_sum (fun d _ => Finset.card_image_le)
        _ = ∑ d ∈ Finset.Icc 2 M, (M / d) ^ 2 := by
            refine Finset.sum_congr rfl (fun d _ => ?_)
            simp [Finset.card_product, sq]
    have h2 : (∑ d ∈ Finset.Icc 2 M, ((M / d : ℕ) : ℝ) ^ 2) ≤ (3 / 4 : ℝ) * (M : ℝ) ^ 2 := by
      rcases eq_or_lt_of_le hM with rfl | hM2
      · norm_num
      · have hsplit : Finset.Icc 2 M = insert 2 (Finset.Icc 3 M) := by
          ext d; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hterm2 : (((M / 2 : ℕ) : ℝ) ^ 2) ≤ (M : ℝ) ^ 2 / 4 := by
          have hdiv : ((M / 2 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
            have := Nat.div_mul_le_self M 2
            have : (((M / 2 : ℕ) : ℝ)) * 2 ≤ (M : ℝ) := by exact_mod_cast this
            linarith
          have hnn : (0 : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        have htail : (∑ d ∈ Finset.Icc 3 M, ((M / d : ℕ) : ℝ) ^ 2) ≤ (M : ℝ) ^ 2 / 2 := by
          by_cases hM3 : 3 ≤ M
          · have hle : ∑ d ∈ Finset.Icc 3 M, ((M / d : ℕ) : ℝ) ^ 2 ≤
                ∑ d ∈ Finset.Icc 3 M, (M : ℝ) ^ 2 * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
              refine Finset.sum_le_sum (fun d hd => ?_)
              simp only [Finset.mem_Icc] at hd
              have hd0 : (0 : ℝ) < d := by
                have : (3 : ℝ) ≤ d := by exact_mod_cast hd.1
                linarith
              have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
                have : (3 : ℝ) ≤ d := by exact_mod_cast hd.1
                linarith
              have hdiv : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / d := by
                have := Nat.div_mul_le_self M d
                have : (((M / d : ℕ) : ℝ)) * d ≤ (M : ℝ) := by exact_mod_cast this
                exact (le_div_iff₀ hd0).mpr this
              have hsq : ((M / d : ℕ) : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 / (d : ℝ) ^ 2 := by
                have hnn : (0 : ℝ) ≤ ((M / d : ℕ) : ℝ) := Nat.cast_nonneg _
                calc ((M / d : ℕ) : ℝ) ^ 2
                    ≤ ((M : ℝ) / d) ^ 2 := by nlinarith
                  _ = (M : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
              have hfrac : (1 : ℝ) / (d : ℝ) ^ 2 ≤ 1 / ((d : ℝ) - 1) - 1 / (d : ℝ) := by
                rw [div_sub_div _ _ (ne_of_gt hd1) (ne_of_gt hd0)]
                have hnum : (1 : ℝ) * (d : ℝ) - ((d : ℝ) - 1) * 1 = 1 := by ring
                rw [hnum, one_div, one_div]
                gcongr
                · nlinarith
              calc ((M / d : ℕ) : ℝ) ^ 2
                  ≤ (M : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) := by rw [mul_one_div]; exact hsq
                _ ≤ (M : ℝ) ^ 2 * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by gcongr
            have htel : ∑ d ∈ Finset.Icc 3 M, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
                1 / 2 - 1 / (M : ℝ) := by
              have hIcc : Finset.Icc 3 M = Finset.Ico 3 (M + 1) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
              have hcongr : ∑ d ∈ Finset.Icc 3 M, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) =
                  ∑ d ∈ Finset.Ico 2 M, ((-(1 : ℝ) / ((d + 1 : ℕ) : ℝ)) - (-(1 : ℝ) / (d : ℝ))) := by
                rw [hIcc, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
                have hlen : M + 1 - 3 = M - 2 := by omega
                rw [hlen]
                refine Finset.sum_congr rfl (fun k _ => ?_)
                push_cast
                ring
              rw [hcongr, Finset.sum_Ico_sub (f := fun k : ℕ => -(1 : ℝ) / (k : ℝ)) (by omega : 2 ≤ M)]
              norm_num
              ring
            calc ∑ d ∈ Finset.Icc 3 M, ((M / d : ℕ) : ℝ) ^ 2
                ≤ ∑ d ∈ Finset.Icc 3 M, (M : ℝ) ^ 2 * (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := hle
              _ = (M : ℝ) ^ 2 * ∑ d ∈ Finset.Icc 3 M, (1 / ((d : ℝ) - 1) - 1 / (d : ℝ)) := by
                  rw [← Finset.mul_sum]
              _ = (M : ℝ) ^ 2 * (1 / 2 - 1 / (M : ℝ)) := by rw [htel]
              _ ≤ (M : ℝ) ^ 2 / 2 := by
                  have : (0 : ℝ) < (M : ℝ) := by positivity
                  nlinarith [one_div_pos.mpr this]
          · have : Finset.Icc 3 M = ∅ := by ext d; simp; omega
            rw [this, Finset.sum_empty]
            positivity
        linarith
    have h1r : (B.card : ℝ) ≤ ∑ d ∈ Finset.Icc 2 M, ((M / d : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
    linarith
  have hUSr : (M : ℝ) ^ 2 = (S.card : ℝ) + (B.card : ℝ) := by
    have : M * M = S.card + B.card := by rw [← hU, hUS]
    rw [sq]
    exact_mod_cast this
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370259.main) := by
  intro hmain
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ := hmain 3 (by decide)
  let v₁ : Fin 3 → ℤ := ![1, 0, 0]
  let v₂ : Fin 3 → ℤ := ![0, 1, 0]
  have hgram : gramDet v₁ v₂ = 1 := by
    simp [gramDet, v₁, v₂, Fin.sum_univ_three]
  let N : ℕ := max (4 * (Nat.ceil C₁ + Nat.ceil C₂ + 1)) 2
  have hN1 : 1 ≤ N := by omega
  let M : ℕ := N ^ 3
  have hM1 : 1 ≤ M := Nat.one_le_pow 3 N hN1
  let R : Fin 3 → ℝ := ![(M : ℝ), (M : ℝ), 1]
  have hR1 : ∀ i, 1 ≤ R i := by
    intro i
    have hMr : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    fin_cases i <;> simp [R, hMr]
  have hprod : (∏ i : Fin 3, R i) ^ ((2 : ℝ) / ((3 : ℕ) : ℝ)) = (N : ℝ) ^ 4 := by
    have hM_eq : (M : ℝ) = (N : ℝ) ^ 3 := by push_cast [M]; rfl
    have hprod_base : ∏ i : Fin 3, R i = (N : ℝ) ^ 6 := by
      simp [Fin.prod_univ_three, R, hM_eq]
      ring
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    rw [hprod_base, show ((3 : ℕ) : ℝ) = 3 by norm_num]
    rw [← Real.rpow_natCast (N : ℝ) 6, ← Real.rpow_mul hN0]
    norm_num
  have hupper := hbound v₁ v₂ (by rw [hgram]; norm_num) R hR1
  rw [hprod, hgram, Real.sqrt_one, div_one] at hupper
  let S := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p => Nat.Coprime p.1 p.2)
  let f : ℕ × ℕ → Fin 3 → ℤ := fun p => ![(p.1 : ℤ), (p.2 : ℤ), 0]
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext h0 h1
  have hf_sub : ((S.image f : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) ⊆ countedSet v₁ v₂ R := by
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_image, S, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at hx
    rcases hx with ⟨⟨a, b⟩, ⟨⟨⟨ha1, haM⟩, ⟨hb1, hbM⟩⟩, hcop⟩, rfl⟩
    refine ⟨⟨a, b, ?_⟩, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [f, v₁, v₂]
    · rintro ⟨r, y, hr2, hy⟩
      have hy0 : (a : ℤ) = (r : ℤ) * y 0 := by simpa [f] using congrFun hy 0
      have hy1 : (b : ℤ) = (r : ℤ) * y 1 := by simpa [f] using congrFun hy 1
      have hdvd_a : r ∣ a := by
        have h := congrArg Int.natAbs hy0
        simp [Int.natAbs_mul] at h
        exact ⟨(y 0).natAbs, h⟩
      have hdvd_b : r ∣ b := by
        have h := congrArg Int.natAbs hy1
        simp [Int.natAbs_mul] at h
        exact ⟨(y 1).natAbs, h⟩
      have hdvd_g : r ∣ Nat.gcd a b := Nat.dvd_gcd hdvd_a hdvd_b
      rw [hcop] at hdvd_g
      have : r ≤ 1 := Nat.le_of_dvd (by omega) hdvd_g
      omega
    · intro i
      fin_cases i
      · simp [f, R]; exact_mod_cast haM
      · simp [f, R]; exact_mod_cast hbM
      · simp [f, R]
  have hfin : (countedSet v₁ v₂ R).Finite := by
    refine Set.Finite.subset (Set.Finite.pi' (fun _ => (Finset.Icc (-(M : ℤ)) M : Set ℤ).toFinite)) ?_
    intro x hx
    intro i
    simp only [Finset.mem_coe, Finset.mem_Icc]
    have hxi := hx.2.2 i
    have hRi : R i ≤ (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
      fin_cases i <;> simp [R, this]
    have habs : |(x i : ℝ)| ≤ (M : ℝ) := le_trans hxi hRi
    have hle : -(M : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) ≤ (M : ℝ) := abs_le.mp habs
    exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩
  have hcard_le : S.card ≤ (countedSet v₁ v₂ R).ncard := by
    calc S.card
        = (S.image f).card := (Finset.card_image_of_injective S hf_inj).symm
      _ = ((S.image f : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (countedSet v₁ v₂ R).ncard := Set.ncard_le_ncard hf_sub hfin
  have hlower : (M : ℝ) ^ 2 / 4 ≤ ((countedSet v₁ v₂ R).ncard : ℝ) := by
    have h1 := coprime_pairs_lower_bound M hM1
    have h2 : (S.card : ℝ) ≤ ((countedSet v₁ v₂ R).ncard : ℝ) := by exact_mod_cast hcard_le
    linarith
  have hcomb : (N : ℝ) ^ 6 / 4 ≤ C₁ * (N : ℝ) ^ 4 + C₂ := by
    have hM_eq : (M : ℝ) ^ 2 = (N : ℝ) ^ 6 := by push_cast [M]; ring
    linarith
  have hN_big : 4 * (C₁ + C₂ + 1) ≤ (N : ℝ) := by
    have h1 : (4 * (Nat.ceil C₁ + Nat.ceil C₂ + 1) : ℕ) ≤ N := le_max_left _ _
    have h2 : (4 * (Nat.ceil C₁ + Nat.ceil C₂ + 1) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
    have hC1' : C₁ ≤ (Nat.ceil C₁ : ℝ) := Nat.le_ceil C₁
    have hC2' : C₂ ≤ (Nat.ceil C₂ : ℝ) := Nat.le_ceil C₂
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right (4 * (Nat.ceil C₁ + Nat.ceil C₂ + 1)) 2)
  have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := by
    have : (1 : ℝ) ≤ (N : ℝ) := by linarith
    exact one_le_pow₀ this
  have hN2_le : 4 * (C₁ + C₂ + 1) ≤ (N : ℝ) ^ 2 := by
    nlinarith
  nlinarith
