import OMAStatements.S_mo_480027

open OMA.S_mo_480027

namespace Mo480027Proof

private lemma s_zero : s 0 = 1 := by
  have hnth : Nat.nth (fun n : ℕ => 0 < n ∧ Squarefree n) 0 = 1 := by
    rw [Nat.nth_zero]
    exact IsLeast.csInf_eq ⟨⟨Nat.one_pos, squarefree_one⟩, fun _ h => h.1⟩
  simp [s, hnth]

private lemma card_values_le (R K : ℕ) (hK : 0 < K) :
    (values R K).card ≤ (R + 1) ^ (K - 1) := by
  let g : (Fin (K - 1) → Fin (R + 1)) → ℝ := fun b =>
    Int.fract (∑ j : Fin (K - 1), (b j : ℕ) * s (j.val + 1))
  have hsub : values R K ⊆ Finset.univ.image g := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
    refine Finset.mem_image.mpr ⟨fun j => a ⟨j.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
    dsimp [g]
    have hsplit : ∑ i : Fin K, ((a i : ℕ) : ℝ) * s i =
        ((a ⟨0, hK⟩ : ℕ) : ℝ) + ∑ j : Fin (K - 1), ((a ⟨j.val + 1, by omega⟩ : ℕ) : ℝ) * s (j.val + 1) := by
      have hfin : (∑ i : Fin K, ((a i : ℕ) : ℝ) * s i) =
          ((a ⟨0, hK⟩ : ℕ) : ℝ) * s 0 +
            ∑ j : Fin (K - 1), ((a ⟨j.val + 1, by omega⟩ : ℕ) : ℝ) * s (j.val + 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
        rw [Fin.sum_univ_succ]
        simp [Fin.succ]
      rw [hfin, s_zero, mul_one]
    rw [hsplit, Int.fract_natCast_add]
  calc (values R K).card
    _ ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (K - 1) → Fin (R + 1))).card := Finset.card_image_le
    _ = (R + 1) ^ (K - 1) := by simp [Finset.card_univ]

end Mo480027Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480027.main) := by
  rintro ⟨c, hc, N, hN⟩
  let R := max N 1
  let K := max N 1
  have hNR : N ≤ R := le_max_left _ _
  have hNK : N ≤ K := le_max_left _ _
  have hR : 0 < R := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hK : 0 < K := lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have h1 := hN R K hNR hNK hR hK
  have hcard : ((values R K).card : ℝ) ≤ ((R + 1 : ℕ) : ℝ) ^ (K - 1) := by
    exact_mod_cast Mo480027Proof.card_values_le R K hK
  have h2 : c * ((R + 1 : ℕ) : ℝ) ^ K ≤ ((R + 1 : ℕ) : ℝ) ^ (K - 1) := h1.trans hcard
  have hpow : ((R + 1 : ℕ) : ℝ) ^ K = ((R + 1 : ℕ) : ℝ) ^ (K - 1) * ((R + 1 : ℕ) : ℝ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
    rw [hk, Nat.succ_sub_one, pow_succ]
  have hpos : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) ^ (K - 1) := by positivity
  rw [hpow] at h2
  have hR_le : c * ((R + 1 : ℕ) : ℝ) ≤ 1 := by
    have hmul : c * (((R + 1 : ℕ) : ℝ) ^ (K - 1) * ((R + 1 : ℕ) : ℝ)) ≤
        ((R + 1 : ℕ) : ℝ) ^ (K - 1) * 1 := by
      simpa using h2
    have hmul' : ((R + 1 : ℕ) : ℝ) ^ (K - 1) * (c * ((R + 1 : ℕ) : ℝ)) ≤
        ((R + 1 : ℕ) : ℝ) ^ (K - 1) * 1 := by
      linarith
    exact le_of_mul_le_mul_left hmul' hpos
  have hR_ge : (2 : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
    have : 1 ≤ R := le_max_right _ _
    exact_mod_cast (by omega : 2 ≤ R + 1)
  have hc2 : (3 / 4 : ℝ) * 2 < c * ((R + 1 : ℕ) : ℝ) := by
    nlinarith
  linarith
