import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2

theorem OMA.aux_main : ∀ k D M B T : ℕ, 0 < D → 8 * D * (k + 1) ≤ B →
    64 * D ^ 2 * (k + 1) ^ 2 * M ≤ T → 8 * D * (k + 1) < T →
    D * (2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < T := by
  intro k D M B T hD hB hM hT
  set a := D * (k + 1) with ha
  have hB' : 8 * a ≤ B := by rw [ha]; linarith
  have hT' : 8 * a < T := by rw [ha]; linarith
  have hM' : 64 * a ^ 2 * M ≤ T := by rw [ha]; nlinarith
  have hBpos : 0 < B := by
    have : 0 < a := Nat.mul_pos hD (Nat.succ_pos k)
    omega
  have h1 : 8 * a * (T / B) ≤ T :=
    (Nat.mul_le_mul_right _ hB').trans (Nat.mul_div_le T B)
  have hs : Nat.sqrt (M * T) * Nat.sqrt (M * T) ≤ M * T := Nat.sqrt_le (M * T)
  have h2 : 8 * a * Nat.sqrt (M * T) ≤ T := by
    by_contra hcon
    push Not at hcon
    have : T * T < (8 * a * Nat.sqrt (M * T)) * (8 * a * Nat.sqrt (M * T)) :=
      Nat.mul_lt_mul'' hcon hcon
    have h3 : (8 * a * Nat.sqrt (M * T)) * (8 * a * Nat.sqrt (M * T))
        = 64 * a ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
    have h4 : 64 * a ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) ≤ 64 * a ^ 2 * (M * T) :=
      Nat.mul_le_mul_left _ hs
    have h5 : 64 * a ^ 2 * (M * T) ≤ T * T := by
      calc 64 * a ^ 2 * (M * T) = (64 * a ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right _ hM'
    omega
  have h6 : D * (2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1))
      = 2 * a * (T / B) + 2 * a * Nat.sqrt (M * T) + 2 * a := by rw [ha]; ring
  rw [h6]
  have e1 : 8 * a * (T / B) = 4 * (2 * a * (T / B)) := by ring
  have e2 : 8 * a * Nat.sqrt (M * T) = 4 * (2 * a * Nat.sqrt (M * T)) := by ring
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R2.H3 := OMA.aux_main
