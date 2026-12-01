import OMAStatements.S_mo_120593
import Mathlib

open OMA.S_mo_120593

private lemma card_candidateBases_le (n d : ℕ) (hn : 1 ≤ n) :
    (candidateBases n d).card ≤ Nat.sqrt n + 3 := by
  have hsqrt : 1 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have h1 : (candidateBases n d).card ≤
      (Finset.Icc 2 (Nat.sqrt n) ∪ {n, n + 1, n - d, n / d - 1}).card :=
    Finset.card_filter_le _ _
  have h2 : (Finset.Icc 2 (Nat.sqrt n) ∪ {n, n + 1, n - d, n / d - 1}).card ≤
      (Finset.Icc 2 (Nat.sqrt n)).card + ({n, n + 1, n - d, n / d - 1} : Finset ℕ).card :=
    Finset.card_union_le _ _
  have h3 : (Finset.Icc 2 (Nat.sqrt n)).card = Nat.sqrt n + 1 - 2 := Nat.card_Icc 2 (Nat.sqrt n)
  have h4 : ({n, n + 1, n - d, n / d - 1} : Finset ℕ).card ≤ 4 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) ?_
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) ?_
    simp
  omega

private lemma digits_two_digit {b n : ℕ} (hb : 2 ≤ b) (hbn : b ≤ n) (hlt : n < b * b) :
    Nat.digits b n = [n % b, n / b] := by
  have hn_pos : 0 < n := by omega
  have hdiv_pos : 0 < n / b := Nat.div_pos hbn (by omega)
  have hdiv_lt : n / b < b := Nat.div_lt_of_lt_mul hlt
  rw [Nat.digits_of_two_le_of_pos hb hn_pos, Nat.digits_of_lt b (n / b) (by omega) hdiv_lt]

private lemma exists_candidate_ge {n d b : ℕ} (hn : 1 ≤ n) (hb : 2 ≤ b) :
    ∃ b' ∈ candidateBases n d, (Nat.digits b n).count d ≤ (Nat.digits b' n).count d := by
  by_cases hsq : b ≤ Nat.sqrt n
  · refine ⟨b, ?_, le_rfl⟩
    simp [candidateBases, hb, hsq]
  · have hlt_sq : n < b * b := Nat.sqrt_lt.mp (Nat.lt_of_not_ge hsq)
    by_cases hnb : n < b
    · refine ⟨n + 1, ?_, ?_⟩
      · simp [candidateBases]; omega
      · rw [Nat.digits_of_lt b n (by omega) hnb,
          Nat.digits_of_lt (n + 1) n (by omega) (by omega)]
    · have hbn : b ≤ n := Nat.le_of_not_lt hnb
      have hdig : Nat.digits b n = [n % b, n / b] := digits_two_digit hb hbn hlt_sq
      rw [hdig]
      by_cases hboth : n % b = d ∧ n / b = d
      · rcases hboth with ⟨hmod, hdiv⟩
        have hd_pos : 1 ≤ d := by
          have : 1 ≤ n / b := Nat.div_pos hbn (by omega)
          omega
        have hn_eq : n = d * (b + 1) := by
          have hdm := Nat.div_add_mod n b
          rw [hdiv, hmod] at hdm
          linarith
        have hb_eq : b = n / d - 1 := by
          rw [hn_eq, Nat.mul_div_right _ (by omega)]
          omega
        refine ⟨b, ?_, ?_⟩
        · simp [candidateBases, hb_eq]; omega
        · rw [hdig]
      · by_cases hone : n % b = d ∨ n / b = d
        · have hcnt_le : ([n % b, n / b] : List ℕ).count d ≤ 1 := by
            simp only [List.count_cons, List.count_nil]
            rcases hone with hmod | hdiv
            · have hdiv_ne : n / b ≠ d := fun h => hboth ⟨hmod, h⟩
              simp [hmod, hdiv_ne]
            · have hmod_ne : n % b ≠ d := fun h => hboth ⟨h, hdiv⟩
              simp [hmod_ne, hdiv]
          by_cases hd2 : d < 2
          · refine ⟨n, ?_, ?_⟩
            · simp [candidateBases]; omega
            · have hn2 : 2 ≤ n := by omega
              have hdig_n : Nat.digits n n = [0, 1] := by
                have := digits_two_digit hn2 le_rfl (by nlinarith)
                simpa [Nat.mod_self, Nat.div_self (by omega : 0 < n)] using this
              rw [hdig_n]
              have hd_cases : d = 0 ∨ d = 1 := by omega
              rcases hd_cases with rfl | rfl <;> simp at hcnt_le ⊢ <;> omega
          · have hd_ge2 : 2 ≤ d := Nat.le_of_not_lt hd2
            have h2d : 2 * d < n := by
              rcases hone with hmod | hdiv
              · have hdb : d < b := hmod ▸ Nat.mod_lt n (by omega)
                have hdiv_pos : 1 ≤ n / b := Nat.div_pos hbn (by omega)
                have hdm := Nat.div_add_mod n b
                nlinarith
              · have hdb : d < b := hdiv ▸ Nat.div_lt_of_lt_mul hlt_sq
                have hb3 : 3 * d ≤ b * d := Nat.mul_le_mul_right d (by omega)
                have hdm := Nat.div_add_mod n b
                rw [hdiv] at hdm
                omega
            have hdn : d < n - d := by omega
            refine ⟨n - d, ?_, ?_⟩
            · simp [candidateBases]; omega
            · have hbase : 2 ≤ n - d := by omega
              have hle_n : n - d ≤ n := Nat.sub_le n d
              have hnd_eq : n - d + d = n := by omega
              have hlt_sq' : n < (n - d) * (n - d) := by nlinarith
              have hdig' : Nat.digits (n - d) n = [n % (n - d), n / (n - d)] :=
                digits_two_digit hbase hle_n hlt_sq'
              have hmod' : n % (n - d) = d := by
                calc n % (n - d) = (n - d + d) % (n - d) := by rw [hnd_eq]
                  _ = d % (n - d) := Nat.add_mod_left _ _
                  _ = d := Nat.mod_eq_of_lt hdn
              rw [hdig', hmod']
              calc ([n % b, n / b] : List ℕ).count d ≤ 1 := hcnt_le
                _ ≤ ([d, n / (n - d)] : List ℕ).count d := by simp
        · refine ⟨n + 1, ?_, ?_⟩
          · simp [candidateBases]; omega
          · rcases not_or.mp hone with ⟨hmod, hdiv⟩
            have hcnt0 : ([n % b, n / b] : List ℕ).count d = 0 := by
              simp [hmod, hdiv]
            omega

theorem OMA.solution : type_of% @OMA.S_mo_120593.main := by
  intro n hn d
  refine ⟨card_candidateBases_le n d hn, ?_, ?_⟩
  · intro b hb
    exact (Finset.mem_filter.mp hb).2
  · have hne : (candidateBases n d).Nonempty := by
      refine ⟨n + 1, ?_⟩
      simp [candidateBases]; omega
    obtain ⟨b', hb'_mem, hb'_max⟩ :=
      Finset.exists_max_image (candidateBases n d) (fun b => (Nat.digits b n).count d) hne
    refine ⟨b', hb'_mem, fun b hb => ?_⟩
    obtain ⟨b'', hb''_mem, hb''_ge⟩ := exists_candidate_ge (d := d) hn hb
    exact le_trans hb''_ge (hb'_max b'' hb''_mem)
