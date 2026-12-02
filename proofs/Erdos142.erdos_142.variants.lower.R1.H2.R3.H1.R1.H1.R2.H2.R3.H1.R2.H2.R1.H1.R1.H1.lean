import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R2.H2.R3.H1.R2.H2.R1.H1.R1
-- Credit: @chenran818
-- H1 := ∀ (p : ℕ) [NeZero p] (G : ZMod p → (Fin (5 - 1) → ZMod p) → ℝ) (B : ℝ),     B * (p : ℝ) ^ 5 ≤ ∑ x : ZMod p, ∑ h : Fin (5 - 1) → ZMod p, G x h →     ∃ h : Fin (5 - 1) → ZMod p, B * (p : ℝ) ≤ ∑ x : ZMod p, G x h

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R1.prove_H1

