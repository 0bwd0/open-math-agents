import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3.H3: hypothesis H3 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2.R3
-- Credit: @ProprietorIvan
-- H3 := ∀ (c : ℝ), 0 < c → ∀ (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),     (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →     ∃ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),       V' ⊆ V ∧ G' ⊆ G ∧       (G.card : ℝ) - (G'.card : ℝ) ≤ c * (V.card : ℝ) ^ 2 ∧       (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧       (∀ p ∈ V', c * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ))

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3.H3 := by
  classical
  intro c hc V G hG
  have key : ∀ (n : ℕ) (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      V'.card = n → V' ⊆ V → G' ⊆ G →
      (∀ L ∈ G', ∀ p ∈ V, p ∈ L → p ∈ V') →
      ((G.card : ℝ) - (G'.card : ℝ) ≤ c * (V.card : ℝ) * ((V.card : ℝ) - (V'.card : ℝ))) →
      ∃ (V'' : Finset ℝ²) (G'' : Finset (AffineSubspace ℝ ℝ²)), V'' ⊆ V ∧ G'' ⊆ G ∧
        (∀ L ∈ G'', ∀ p ∈ V, p ∈ L → p ∈ V'') ∧
        ((G.card : ℝ) - (G''.card : ℝ) ≤ c * (V.card : ℝ) * ((V.card : ℝ) - (V''.card : ℝ))) ∧
        (∀ p ∈ V'', c * (V.card : ℝ) ≤ ((G''.filter (fun L => p ∈ L)).card : ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V' G' hn hV' hG' hclosed hbound
      by_cases hgood : ∀ p ∈ V', c * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ)
      · exact ⟨V', G', hV', hG', hclosed, hbound, hgood⟩
      · simp only [not_forall, not_le] at hgood
        obtain ⟨p, hp, hlt⟩ := hgood
        have hpos : 1 ≤ V'.card := Finset.card_pos.mpr ⟨p, hp⟩
        refine ih (V'.erase p).card ?_ (V'.erase p) (G'.filter (fun L => ¬ p ∈ L)) rfl ?_ ?_ ?_ ?_
        · rw [Finset.card_erase_of_mem hp, ← hn]
          exact Nat.sub_lt hpos one_pos
        · exact (Finset.erase_subset _ _).trans hV'
        · exact (Finset.filter_subset _ _).trans hG'
        · intro L hL q hq hqL
          rw [Finset.mem_filter] at hL
          rw [Finset.mem_erase]
          refine ⟨?_, hclosed L hL.1 q hq hqL⟩
          rintro rfl
          exact hL.2 hqL
        · have hsplit := Finset.card_filter_add_card_filter_not (s := G') (fun L => p ∈ L)
          have h3 : ((G'.filter (fun L => p ∈ L)).card : ℝ) +
              ((G'.filter (fun L => ¬ p ∈ L)).card : ℝ) = (G'.card : ℝ) := by
            exact_mod_cast hsplit
          have hcardV : ((V'.erase p).card : ℝ) = (V'.card : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem hp, Nat.cast_sub hpos, Nat.cast_one]
          rw [hcardV]
          linarith
  obtain ⟨V'', G'', h1, h2, hclosed, hbound, hdeg⟩ :=
    key V.card V G rfl subset_rfl subset_rfl (fun L _ p hp _ => hp) (by simp)
  refine ⟨V'', G'', h1, h2, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ c * (V.card : ℝ) * (V''.card : ℝ) :=
      mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    nlinarith
  · intro L hL
    obtain ⟨hdet, hn⟩ := hG L (h2 hL)
    have hset : ((L : Set ℝ²) ∩ (V'' : Set ℝ²)) = ((L : Set ℝ²) ∩ (V : Set ℝ²)) := by
      ext x
      constructor
      · rintro ⟨hx1, hx2⟩
        exact ⟨hx1, h1 hx2⟩
      · rintro ⟨hx1, hx2⟩
        exact ⟨hx1, hclosed L hL x hx2 hx1⟩
    refine And.intro ?_ (by rw [hset]; exact hn)
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hdet
    exact ⟨a, hclosed _ hL a ha (left_mem_affineSpan_pair ℝ a b), b,
      hclosed _ hL b hb (right_mem_affineSpan_pair ℝ a b), hab, rfl⟩
  · intro p hp
    convert hdeg p hp

