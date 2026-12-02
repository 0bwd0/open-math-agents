import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1
-- Credit: @Oceanswave

/-!
Iterative core pruning by strong induction on `V.card`: if every active point `p ∈ V`
is incident to more than `d` elements of `F`, then `G = F` suffices; otherwise deleting
a point `p ∈ V` with at most `d` incident elements of `F` together with those elements
preserves the strict inequality `V'.card * d < F'.card` while strictly decreasing `V.card`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1.H1 := by
  intro P E _ _ V F inc _ d hcard
  suffices ∀ n : ℕ, ∀ (V : Finset P) (F : Finset E),
      V.card = n → V.card * d < F.card →
      ∃ G ⊆ F, G.Nonempty ∧ ∀ p ∈ V, (∃ L ∈ G, inc p L) → d < (G.filter (inc p)).card by
    exact this V.card V F rfl hcard
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V F hVn hlt
    by_cases hgood : ∀ p ∈ V, (∃ L ∈ F, inc p L) → d < (F.filter (inc p)).card
    · exact ⟨F, Finset.Subset.refl F,
        Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt), hgood⟩
    · have hbad : ∃ p ∈ V, (∃ L ∈ F, inc p L) ∧ (F.filter (inc p)).card ≤ d := by
        by_contra hnone
        apply hgood
        intro p hp hex
        by_contra hle
        exact hnone ⟨p, hp, hex, Nat.le_of_not_lt hle⟩
      obtain ⟨p, hpV, _, hdeg⟩ := hbad
      let V' := V.erase p
      let F' := F.filter (fun L => ¬ inc p L)
      have hV'card : V'.card + 1 = V.card := by
        rw [Finset.card_erase_of_mem hpV]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hpV⟩)
      have hFpart : (F.filter (inc p)).card + F'.card = F.card :=
        Finset.card_filter_add_card_filter_not (inc p)
      have hlt' : V'.card * d < F'.card := by
        have hmul : V'.card * d + d = V.card * d := by
          rw [← hV'card, Nat.add_mul, one_mul]
        omega
      obtain ⟨G, hGF', hGne, hGdeg⟩ := ih V'.card (by omega) V' F' rfl hlt'
      refine ⟨G, hGF'.trans (Finset.filter_subset _ _), hGne, ?_⟩
      intro q hqV hex
      by_cases hqp : q = p
      · subst hqp
        obtain ⟨L, hLG, hinc⟩ := hex
        exact absurd hinc (Finset.mem_filter.mp (hGF' hLG)).2
      · exact hGdeg q (Finset.mem_erase.mpr ⟨hqp, hqV⟩) hex
