import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H2`.

For each row `x : S`, pick `mode x : ℝ` achieving the maximum fiber size of `key` among triples in
`U_x = U.filter (fun e => e.1 = x)` (or `0` when `U_x` is empty). Whenever `e, f ∈ U_x` satisfy
`R e f`, we have `key f = key e`, so the count of `R`-neighbors of `e` in `U_x` is at most the
maximum `key`-fiber size in `U_x`. Summing over `e ∈ U_x` uses `|U_x| ≤ |S|`, and summing over
`x : S` partitions `U.filter (fun e => key e = mode e.1)` by `e.1`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H2]
  intro S U key R hdeg hR
  have hrow : ∀ x : S, ∃ m : ℝ,
      (∑ e ∈ U.filter (fun e => e.1 = x), (U.filter (fun f => f.1 = x ∧ R e f)).card) ≤
        S.card * ((U.filter (fun e => e.1 = x)).filter (fun e => key e = m)).card := by
    intro x
    let Ux := U.filter (fun e => e.1 = x)
    by_cases hne : Ux.Nonempty
    · obtain ⟨e0, _, he0max⟩ :=
        Finset.exists_max_image Ux (fun e => (Ux.filter (fun f => key f = key e)).card) hne
      refine ⟨key e0, ?_⟩
      calc
        ∑ e ∈ Ux, (U.filter (fun f => f.1 = x ∧ R e f)).card
            ≤ ∑ _e ∈ Ux, (Ux.filter (fun f => key f = key e0)).card := by
              refine Finset.sum_le_sum fun e he => ?_
              have hsub : U.filter (fun f => f.1 = x ∧ R e f) ⊆
                  Ux.filter (fun f => key f = key e) := by
                intro f hf
                obtain ⟨hfU, hfx, href⟩ := Finset.mem_filter.mp hf
                obtain ⟨heU, hex⟩ := Finset.mem_filter.mp he
                refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfU, hfx⟩, ?_⟩
                exact (hR e heU f hfU (hex.trans hfx.symm) href).symm
              exact (Finset.card_le_card hsub).trans (he0max e he)
        _ = Ux.card * (Ux.filter (fun f => key f = key e0)).card := by
              rw [Finset.sum_const, smul_eq_mul]
        _ ≤ S.card * (Ux.filter (fun f => key f = key e0)).card :=
              Nat.mul_le_mul_right _ (hdeg x)
    · have hempty : Ux = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨0, ?_⟩
      change (∑ e ∈ Ux, (U.filter (fun f => f.1 = x ∧ R e f)).card) ≤
        S.card * (Ux.filter (fun e => key e = 0)).card
      rw [hempty, Finset.sum_empty]
      exact Nat.zero_le _
  obtain ⟨mode, hmode⟩ := Classical.axiomOfChoice hrow
  refine ⟨mode, ?_⟩
  have hpart : (U.filter (fun e => key e = mode e.1)).card =
      ∑ x : S, ((U.filter (fun e => e.1 = x)).filter (fun e => key e = mode x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e : S × S × S => e.1)
      (t := (Finset.univ : Finset S)) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨heU, hkey⟩, hex⟩
      rw [hex] at hkey
      exact ⟨⟨heU, hex⟩, hkey⟩
    · rintro ⟨⟨heU, hex⟩, hkey⟩
      rw [← hex] at hkey
      exact ⟨⟨heU, hkey⟩, hex⟩
  calc
    ∑ x : S, ∑ e ∈ U.filter (fun e => e.1 = x), (U.filter (fun f => f.1 = x ∧ R e f)).card
        ≤ ∑ x : S, S.card * ((U.filter (fun e => e.1 = x)).filter (fun e => key e = mode x)).card :=
          Finset.sum_le_sum fun x _ => hmode x
    _ = S.card * ∑ x : S, ((U.filter (fun e => e.1 = x)).filter (fun e => key e = mode x)).card := by
          rw [Finset.mul_sum]
    _ = S.card * (U.filter (fun e => key e = mode e.1)).card := by
          rw [← hpart]
