import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H3 := by
  intro k D M B T hD hB hM hT
  set E := 2 * (k + 1) with hE
  set s := Nat.sqrt (M * T) with hs
  -- 4 * (D * E) = 8 * D * (k + 1)
  have hc : 4 * (D * E) = 8 * D * (k + 1) := by rw [hE]; ring
  -- first term
  have h1 : 4 * (D * E) * (T / B) ≤ T := by
    calc 4 * (D * E) * (T / B) ≤ B * (T / B) := Nat.mul_le_mul_right _ (hc ▸ hB)
      _ ≤ T := Nat.mul_div_le T B
  -- second term
  have hss : s * s ≤ M * T := Nat.sqrt_le (M * T)
  have hM' : (4 * (D * E)) * (4 * (D * E)) * M ≤ T := by
    have : (4 * (D * E)) * (4 * (D * E)) * M = 64 * D ^ 2 * (k + 1) ^ 2 * M := by rw [hE]; ring
    rw [this]; exact hM
  have h2 : 4 * (D * E) * s ≤ T := by
    have hsq : (4 * (D * E) * s) * (4 * (D * E) * s) ≤ T * T := by
      calc (4 * (D * E) * s) * (4 * (D * E) * s)
          = (4 * (D * E)) * (4 * (D * E)) * (s * s) := by ring
        _ ≤ (4 * (D * E)) * (4 * (D * E)) * (M * T) := Nat.mul_le_mul_left _ hss
        _ = ((4 * (D * E)) * (4 * (D * E)) * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right _ hM'
    exact Nat.mul_self_le_mul_self_iff.mp hsq
  have h3 : 4 * (D * E) < T := hc ▸ hT
  have hsum : 4 * (D * (E * (T / B + s + 1))) < 4 * T := by
    have : 4 * (D * (E * (T / B + s + 1)))
        = 4 * (D * E) * (T / B) + 4 * (D * E) * s + 4 * (D * E) := by ring
    rw [this]; omega
  have : D * (E * (T / B + s + 1)) < T := by omega
  simpa [hE, mul_assoc] using this
