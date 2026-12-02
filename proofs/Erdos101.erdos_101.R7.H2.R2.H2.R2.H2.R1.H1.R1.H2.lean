import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1
-- Credit: @Oceanswave

/-!
Projective invariance of the cross-ratio under a Möbius transformation
`y i * (d * x i + e) = a * x i + b`: subtracting the defining relations yields
`(y i - y j) * (d * x i + e) * (d * x j + e) = (a * e - b * d) * (x i - x j)`,
and multiplying the cleared cross-ratio identity by `∏ i, (d * x i + e)` cancels all factors.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro x y a b d e _ hrel hx hy
  have hdiff : ∀ i j : Fin 4,
      (y i - y j) * (d * x i + e) * (d * x j + e) = (a * e - b * d) * (x i - x j) := by
    intro i j
    have hi := (hrel i).2
    have hj := (hrel j).2
    linear_combination (d * x j + e) * hi - (d * x i + e) * hj
  have hy30 : y 3 - y 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hy h) (by decide))
  have hy12 : y 1 - y 2 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hy h) (by decide))
  have hx30 : x 3 - x 0 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  have hx12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr (fun h => absurd (hx h) (by decide))
  rw [div_eq_div_iff (mul_ne_zero hy30 hy12) (mul_ne_zero hx30 hx12)]
  have hD : (d * x 0 + e) * (d * x 1 + e) * (d * x 2 + e) * (d * x 3 + e) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hrel 0).1 (hrel 1).1) (hrel 2).1) (hrel 3).1
  apply mul_right_cancel₀ hD
  have h32 := hdiff 3 2
  have h10 := hdiff 1 0
  have h30 := hdiff 3 0
  have h12 := hdiff 1 2
  calc
    (y 3 - y 2) * (y 1 - y 0) * ((x 3 - x 0) * (x 1 - x 2)) *
        ((d * x 0 + e) * (d * x 1 + e) * (d * x 2 + e) * (d * x 3 + e))
      = ((y 3 - y 2) * (d * x 3 + e) * (d * x 2 + e)) *
          ((y 1 - y 0) * (d * x 1 + e) * (d * x 0 + e)) * ((x 3 - x 0) * (x 1 - x 2)) := by ring
    _ = ((a * e - b * d) * (x 3 - x 2)) * ((a * e - b * d) * (x 1 - x 0)) *
          ((x 3 - x 0) * (x 1 - x 2)) := by rw [h32, h10]
    _ = ((x 3 - x 2) * (x 1 - x 0)) *
          (((a * e - b * d) * (x 3 - x 0)) * ((a * e - b * d) * (x 1 - x 2))) := by ring
    _ = ((x 3 - x 2) * (x 1 - x 0)) *
          (((y 3 - y 0) * (d * x 3 + e) * (d * x 0 + e)) *
            ((y 1 - y 2) * (d * x 1 + e) * (d * x 2 + e))) := by rw [← h30, ← h12]
    _ = (x 3 - x 2) * (x 1 - x 0) * ((y 3 - y 0) * (y 1 - y 2)) *
          ((d * x 0 + e) * (d * x 1 + e) * (d * x 2 + e) * (d * x 3 + e)) := by ring
