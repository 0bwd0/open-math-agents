import OMAStatements.S_mo_378391

namespace OMA.X_mo_378391

abbrev E := EuclideanSpace ℝ (Fin 2)

theorem d (a b c e : ℝ) : dist (!₂[a, b] : E) (!₂[c, e]) = √((a - c) ^ 2 + (b - e) ^ 2) := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

noncomputable def p : Fin 4 → E := ![!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[1, 2]]

theorem pairs_card :
    (Finset.univ.filter fun e : Fin 4 × Fin 4 => e.1 < e.2).card = 6 := by decide

end OMA.X_mo_378391

set_option maxHeartbeats 2000000 in
open OMA.X_mo_378391 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_378391.main) := by
  intro h
  obtain ⟨S, hS, hcard, hdet⟩ := h 4 (by norm_num) p
  have hmiss : ∃ e ∈ (Finset.univ.filter fun e : Fin 4 × Fin 4 => e.1 < e.2), e ∉ S := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    have := Finset.card_le_card hc
    rw [pairs_card] at this
    omega
  obtain ⟨⟨a, b⟩, hab, hnot⟩ := hmiss
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
  -- for each missing pair, reflect one point across the line through the other two
  have key : ∀ q : Fin 4 → E, (∀ c e : Fin 4, c < e → (c, e) ≠ (a, b) →
      dist (q c) (q e) = dist (p c) (p e)) → dist (q a) (q b) = dist (p a) (p b) := by
    intro q hq
    refine hdet q (fun e he => ?_) a b
    exact hq e.1 e.2 (hS e he) (fun h => hnot (h ▸ he))
  fin_cases a <;> fin_cases b <;> simp at hab
  · -- missing (0,1): reflect point 0 across the line through 2 and 3
    have := key ![!₂[-1, 1], !₂[1, 0], !₂[0, 1], !₂[1, 2]] (by
      intro c e hce hne
      fin_cases c <;> fin_cases e <;> simp only [Prod.mk.injEq, ne_eq] at hce hne <;>
        simp [p, d] at hce hne ⊢ <;> norm_num)
    simp [p, d] at this
    try norm_num at this
    try (have h2 := congrArg (fun x : ℝ => x ^ 2) this; norm_num [div_pow] at h2)
  · -- missing (0,2): reflect point 0 across x = 1
    have := key ![!₂[2, 0], !₂[1, 0], !₂[0, 1], !₂[1, 2]] (by
      intro c e hce hne
      fin_cases c <;> fin_cases e <;> simp only [Prod.mk.injEq, ne_eq] at hce hne <;>
        simp [p, d] at hce hne ⊢ <;> norm_num)
    simp [p, d] at this
    try norm_num at this
    try (have h2 := congrArg (fun x : ℝ => x ^ 2) this; norm_num [div_pow] at h2)
  · -- missing (0,3): reflect point 0 across x + y = 1
    have := key ![!₂[1, 1], !₂[1, 0], !₂[0, 1], !₂[1, 2]] (by
      intro c e hce hne
      fin_cases c <;> fin_cases e <;> simp only [Prod.mk.injEq, ne_eq] at hce hne <;>
        simp [p, d] at hce hne ⊢ <;> norm_num)
    simp [p, d] at this
    try norm_num at this
    try (have h2 := congrArg (fun x : ℝ => x ^ 2) this; norm_num [div_pow] at h2)
  · -- missing (1,2): reflect point 1 across y = 2x
    have := key ![!₂[0, 0], !₂[-3 / 5, 4 / 5], !₂[0, 1], !₂[1, 2]] (by
      intro c e hce hne
      fin_cases c <;> fin_cases e <;> simp only [Prod.mk.injEq, ne_eq] at hce hne <;>
        simp [p, d] at hce hne ⊢ <;> norm_num)
    simp [p, d] at this
    try norm_num at this
    try (have h2 := congrArg (fun x : ℝ => x ^ 2) this; norm_num [div_pow] at h2)
  · -- missing (1,3): reflect point 1 across x = 0
    have := key ![!₂[0, 0], !₂[-1, 0], !₂[0, 1], !₂[1, 2]] (by
      intro c e hce hne
      fin_cases c <;> fin_cases e <;> simp only [Prod.mk.injEq, ne_eq] at hce hne <;>
        simp [p, d] at hce hne ⊢ <;> norm_num)
    simp [p, d] at this
    try norm_num at this
    try (have h2 := congrArg (fun x : ℝ => x ^ 2) this; norm_num [div_pow] at h2)
  · -- missing (2,3): reflect point 2 across y = 0
    have := key ![!₂[0, 0], !₂[1, 0], !₂[0, -1], !₂[1, 2]] (by
      intro c e hce hne
      fin_cases c <;> fin_cases e <;> simp only [Prod.mk.injEq, ne_eq] at hce hne <;>
        simp [p, d] at hce hne ⊢ <;> norm_num)
    simp [p, d] at this
    try norm_num at this
    try (have h2 := congrArg (fun x : ℝ => x ^ 2) this; norm_num [div_pow] at h2)
