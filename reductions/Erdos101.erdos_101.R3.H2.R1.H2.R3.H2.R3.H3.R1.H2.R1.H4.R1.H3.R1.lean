import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1
/-! # Extract a two-row family with distinct companion points
A positive-density common-neighbor pair contains a subfamily with all chosen points of each auxiliary color distinct. The cost in the number of columns is at most five. -/
-- Credit: @Aranduil
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical
noncomputable section
namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1_H3_R1
/-- Two rows of m common neighbors contain at least m/5 columns with globally distinct companions. -/
def H1 : Prop := ∀ V A Y C D : Finset ℝ²,∀ E : Finset (ℝ²×ℝ²),
  Disjoint A C → Disjoint A D → Disjoint Y C → Disjoint Y D →
  (∀ x∈A,∀ y∈Y,(x,y)∈E → let L := line[ℝ,x,y]
    L∈linesWithPointsFor 4 (V:Set ℝ²) ∧ (A.filter (fun z=>z∈L)).card=1 ∧
    (Y.filter (fun z=>z∈L)).card=1 ∧ (C.filter (fun z=>z∈L)).card=1 ∧ (D.filter (fun z=>z∈L)).card=1) →
  ∀ u∈A,∀ v∈A,u≠v → let N:=Y.filter (fun y=>(u,y)∈E ∧ (v,y)∈E)
    ∃ S : Finset (↥N), (N.card:ℝ)/5≤(S.card:ℝ) ∧ ∃ c₀ c₁ d₀ d₁ : N→ℝ²,
      let row := fun (Z : Finset ℝ²) (w : ℝ²) (f : N→ℝ²) => Function.Injective f ∧ ∀ y, f y∈Z ∧ f y∈line[ℝ,w,(y:ℝ²)]
      row C u c₀ ∧ row C v c₁ ∧ row D u d₀ ∧ row D v d₁ ∧
      ∀ x∈S,∀ y∈S,c₀ x≠c₁ y ∧ d₀ x≠d₁ y

def H2 : Prop :=
  ∀ K : ℕ, 3≤K → ∀ κ : ℝ, 0 < κ → 27*κ^2<(1-Real.sqrt κ)^3 → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      let E := (V0 ×ˢ V1).filter (fun z =>
        let L := line[ℝ, z.1, z.2]
        L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
        (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1 ∧
        ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
          p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
      (((V0 ×ˢ V0).filter (fun c => c.1 ≠ c.2 ∧
        let N := V1.filter (fun y=>(c.1,y)∈E ∧ (c.2,y)∈E)
        ∃ S : Finset (↥N), κ*(V.card:ℝ)/5≤(S.card:ℝ) ∧ ∃ c₀ c₁ d₀ d₁ : N→ℝ²,
      let row := fun (Z : Finset ℝ²) (w : ℝ²) (f : N→ℝ²) => Function.Injective f ∧ ∀ y, f y∈Z ∧ f y∈line[ℝ,w,(y:ℝ²)]
      row V2 c.1 c₀ ∧ row V2 c.2 c₁ ∧ row V3 c.1 d₀ ∧ row V3 c.2 d₁ ∧
      ∀ x∈S,∀ y∈S,c₀ x≠c₁ y ∧ d₀ x≠d₁ y)).card:ℝ) < κ*(V.card:ℝ)^2

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1.H3 := by
  intro extract forbid K kr κ kp range
  obtain ⟨N,hn⟩ := forbid K kr κ kp range
  refine ⟨N,?_⟩
  intro V B n disjoint nc budget caps supports A Y C D sub dis E
  have dr := dis
  obtain ⟨_,ac,ad,yc,yd,_⟩ := dr
  have data : ∀ x∈A,∀ y∈Y,(x,y)∈E → let L := line[ℝ,x,y]
    L∈linesWithPointsFor 4 (V:Set ℝ²) ∧ (A.filter (fun z=>z∈L)).card=1 ∧
    (Y.filter (fun z=>z∈L)).card=1 ∧ (C.filter (fun z=>z∈L)).card=1 ∧ (D.filter (fun z=>z∈L)).card=1 := by
    intro x hx y hy em
    obtain ⟨_,rich,a,b,c,d,_⟩ := Finset.mem_filter.mp em
    exact ⟨rich,a,b,c,d⟩
  have previous := hn V B n disjoint nc budget caps supports A Y C D sub dis
  apply lt_of_le_of_lt ?_ previous
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨prod,ne,card⟩ := Finset.mem_filter.mp hz
  obtain ⟨a,b⟩ := Finset.mem_product.mp prod
  obtain ⟨S,sz,rest⟩ := extract V A Y C D E ac ad yc yd data _ a _ b ne
  exact Finset.mem_filter.mpr ⟨prod,ne,S,(div_le_div_of_nonneg_right card (by norm_num : (0:ℝ)≤5)).trans sz,rest⟩
end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R3_H3_R1_H2_R1_H4_R1_H3_R1
