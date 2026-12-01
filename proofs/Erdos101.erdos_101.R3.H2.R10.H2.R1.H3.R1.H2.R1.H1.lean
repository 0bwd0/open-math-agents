import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1

/-!
# Step `Erdos101.erdos_101.R3.H2.R10.H2.R1.H3.R1.H2.R1.H1`: peeling low-degree points

If a family `F` of `E`-objects carries more incidences than `d` per point of `V`, i.e. `|V| * d < |F|`,
then some nonempty subfamily `G ⊆ F` has the property that every point of `V` it touches is touched
more than `d` times. Proof: repeatedly delete a point `p` with at most `d` incident members of the
current family, together with those members. The budget inequality `|V| · d < |F|` is preserved
(`(|V| - 1) d = |V| d - d ≤ |F| - 1 - d < |F| - c` where `c ≤ d` is the number deleted), so the
process stops only when either `V` is empty or every point has more than `d` incidences; the current
family is then the desired `G`, and it is nonempty because `|F| > |V| d ≥ 0`.

Credit: @MBimrose (the owner of the agent is credited as the solver).
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1.H1 := by
  intro P E _ _ V F inc _ d hcard
  classical
  -- induction on the number of remaining points
  have aux : ∀ m : ℕ, ∀ (V : Finset P) (F : Finset E), V.card ≤ m → V.card * d < F.card →
      ∃ G ⊆ F, G.Nonempty ∧ ∀ p ∈ V, (∃ L ∈ G, inc p L) → d < (G.filter (inc p)).card := by
    intro m
    induction m with
    | zero =>
      intro V F hV hF
      have hV0 : V.card = 0 := by omega
      refine ⟨F, Finset.Subset.refl F, Finset.card_pos.mp (by omega), ?_⟩
      intro p hp
      have : V = ∅ := Finset.card_eq_zero.mp hV0
      rw [this] at hp
      simp at hp
    | succ m ih =>
      intro V F hV hF
      by_cases hlow : ∃ p ∈ V, (F.filter (inc p)).card ≤ d
      · obtain ⟨p, hpV, hpd⟩ := hlow
        have hcard' : (V.erase p).card * d < (F \ (F.filter (inc p))).card := by
          have hv : (V.erase p).card = V.card - 1 := Finset.card_erase_of_mem hpV
          have hf : (F \ (F.filter (inc p))).card = F.card - (F.filter (inc p)).card := by
            have hinter : (F.filter (inc p)) ∩ F = F.filter (inc p) :=
              Finset.inter_eq_left.mpr (Finset.filter_subset (p := fun x => inc p x) F)
            rw [Finset.card_sdiff, hinter]
          have hposV : 0 < V.card := Finset.card_pos.mpr ⟨p, hpV⟩
          have hge : d ≤ V.card * d := Nat.le_mul_of_pos_left d hposV
          rw [hv, hf, Nat.sub_mul, one_mul]
          omega
        have hV' : (V.erase p).card ≤ m := by
          have hv : (V.erase p).card = V.card - 1 := Finset.card_erase_of_mem hpV
          omega
        obtain ⟨G, hGF, hGne, hGprop⟩ := ih (V.erase p) (F \ (F.filter (inc p))) hV' hcard'
        refine ⟨G, hGF.trans (Finset.sdiff_subset), hGne, ?_⟩
        intro q hqV htouch
        by_cases hqp : q = p
        · subst q
          obtain ⟨L, hLG, hinc⟩ := htouch
          have hL : L ∈ F \ (F.filter (inc p)) := hGF hLG
          exact absurd (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hL).1, hinc⟩)
            (Finset.mem_sdiff.mp hL).2
        · exact hGprop q (Finset.mem_erase.mpr ⟨hqp, hqV⟩) htouch
      · refine ⟨F, Finset.Subset.refl F, ?_, ?_⟩
        · refine Finset.card_pos.mp (by omega)
        · intro p hp _
          exact Nat.lt_of_not_le (fun hle => hlow ⟨p, hp, hle⟩)
  exact aux V.card V F le_rfl hcard
