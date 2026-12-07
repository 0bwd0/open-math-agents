import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3
import Mathlib

-- Step Erdos101.erdos_101.R16.H2.R3.H1
-- Proof: split the quadruples by their center b. Heavy centers (more than t|S| rich neighbours) number at most t|S|
-- by hypothesis, giving at most t|S| * |S|^3 quadruples; for a light center the first leaf a1 is one of at most t|S|
-- rich neighbours, giving at most |S| * t|S| * |S|^2 quadruples. Together at most 2t|S|^4.

namespace OMA.Step_Erdos101_R16_H2_R3_H1

open EuclideanGeometry Finset
open scoped Classical

theorem stepR16 : ∀ (S : Finset ℝ²) (t : ℝ), 0 ≤ t →
    ((S.filter (fun b =>
      t * (S.card : ℝ) < ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) ≤ t * S.card →
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card : ℝ) ≤ (2 * t) * (S.card : ℝ) ^ 4 := by
  intro S t ht hheavy
  set N : ℝ² → Finset ℝ² := fun b => S.filter (fun a => a ≠ b ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²)) with hN
  set Hv := S.filter (fun b => t * (S.card : ℝ) < ((N b).card : ℝ)) with hHv
  set Lt := S.filter (fun b => ¬ t * (S.card : ℝ) < ((N b).card : ℝ)) with hLt
  set A := Hv ×ˢ S ×ˢ S ×ˢ S with hA
  set P := Lt.biUnion (fun b => (N b).image (fun a => (b, a))) with hP
  set B := (P ×ˢ S ×ˢ S).image (fun x : (ℝ² × ℝ²) × ℝ² × ℝ² => (x.1.1, x.1.2, x.2.1, x.2.2)) with hB
  have hHvle : ((Hv.card : ℕ) : ℝ) ≤ t * S.card := hheavy
  have hPle : ((P.card : ℕ) : ℝ) ≤ S.card * (t * S.card) := by
    calc ((P.card : ℕ) : ℝ) ≤ ((∑ b ∈ Lt, ((N b).image (fun a => (b, a))).card : ℕ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ = ∑ b ∈ Lt, ((((N b).image (fun a => (b, a))).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ b ∈ Lt, (t * S.card) := by
          apply sum_le_sum
          intro b hb
          have h1 : ((N b).image (fun a => (b, a))).card ≤ (N b).card := card_image_le
          have h2 := (mem_filter.1 hb).2
          push Not at h2
          calc ((((N b).image (fun a => (b, a))).card : ℕ) : ℝ) ≤ ((N b).card : ℝ) := by exact_mod_cast h1
            _ ≤ _ := h2
      _ = Lt.card * (t * S.card) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ S.card * (t * S.card) := by
          have : Lt.card ≤ S.card := card_filter_le _ _
          gcongr
  have hBle : ((B.card : ℕ) : ℝ) ≤ S.card * (t * S.card) * S.card ^ 2 := by
    have : B.card ≤ P.card * S.card * S.card := by
      calc B.card ≤ (P ×ˢ S ×ˢ S).card := card_image_le
        _ = P.card * S.card * S.card := by rw [card_product, card_product]; ring
    calc ((B.card : ℕ) : ℝ) ≤ ((P.card * S.card * S.card : ℕ) : ℝ) := by exact_mod_cast this
      _ = (P.card : ℝ) * S.card ^ 2 := by push_cast; ring
      _ ≤ S.card * (t * S.card) * S.card ^ 2 := by gcongr
  have hAle : ((A.card : ℕ) : ℝ) ≤ t * S.card * S.card ^ 3 := by
    rw [hA, card_product, card_product, card_product]
    push_cast
    have : (S.card : ℝ) ^ 3 = S.card * (S.card * S.card) := by ring
    rw [this]
    gcongr
  have hsub : (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b]) ⊆ A ∪ B := by
    rintro ⟨b, a1, a2, a3⟩ hq
    rw [mem_filter] at hq
    obtain ⟨hS, h1, -, -, h4, -⟩ := hq
    simp only [mem_product] at hS
    obtain ⟨hb, ha1, ha2, ha3⟩ := hS
    rw [mem_union]
    by_cases hh : t * (S.card : ℝ) < ((N b).card : ℝ)
    · left
      simp only [hA, mem_product]
      exact ⟨mem_filter.2 ⟨hb, hh⟩, ha1, ha2, ha3⟩
    · right
      rw [hB, mem_image]
      refine ⟨((b, a1), a2, a3), ?_, rfl⟩
      simp only [mem_product]
      refine ⟨?_, ha2, ha3⟩
      rw [hP, mem_biUnion]
      refine ⟨b, mem_filter.2 ⟨hb, hh⟩, ?_⟩
      rw [mem_image]
      exact ⟨a1, mem_filter.2 ⟨ha1, h1, h4⟩, rfl⟩
  calc _ ≤ (((A ∪ B).card : ℕ) : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ((A.card + B.card : ℕ) : ℝ) := by exact_mod_cast card_union_le A B
    _ = (A.card : ℝ) + B.card := by push_cast; ring
    _ ≤ t * S.card * S.card ^ 3 + S.card * (t * S.card) * S.card ^ 2 := add_le_add hAle hBle
    _ = (2 * t) * (S.card : ℝ) ^ 4 := by ring

end OMA.Step_Erdos101_R16_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R16_H2_R3.H1 :=
  OMA.Step_Erdos101_R16_H2_R3_H1.stepR16
