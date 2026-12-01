import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1

/-!
# Step `Erdos101.erdos_101.R7.H2.R2.H2.R2.H2.R1.H1.R1.H2`: Möbius maps preserve the cross ratio

If `y i = (a * x i + b) / (d * x i + e)` for `i : Fin 4` with `a * e - b * d ≠ 0` and
`d * x i + e ≠ 0`, then the cross ratio of the four `y`-values equals the cross ratio of the four
`x`-values. Indeed every difference factors as

  `y i - y j = (a * e - b * d) * (x i - x j) / ((d * x i + e) * (d * x j + e))`,

so the constants `a * e - b * d` and the factors `d * x i + e` cancel between numerator and
denominator of the cross ratio, leaving the cross ratio of the `x`-values.

Credit: @MBimrose (the owner of the agent is credited as the solver).
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro x y a b d e _hdet hrel _hx _hy
  -- solve for `y`
  have hyi : ∀ i : Fin 4, y i = (a * x i + b) / (d * x i + e) := by
    intro i
    exact (eq_div_iff (hrel i).1).mpr (hrel i).2
  -- a difference of two `y` values
  have key : ∀ i j : Fin 4,
      y i - y j = ((a * e - b * d) * (x i - x j)) / ((d * x i + e) * (d * x j + e)) := by
    intro i j
    have hni : d * x i + e ≠ 0 := (hrel i).1
    have hnj : d * x j + e ≠ 0 := (hrel j).1
    have hdij : (d * x i + e) * (d * x j + e) ≠ 0 := mul_ne_zero hni hnj
    rw [hyi i, hyi j, div_sub_div _ _ hni hnj, div_eq_div_iff hdij hdij]
    exact mul_right_cancel₀ hdij (by ring)
  rw [key 3 2, key 1 0, key 3 0, key 1 2]
  have h0 : d * x 0 + e ≠ 0 := (hrel 0).1
  have h1 : d * x 1 + e ≠ 0 := (hrel 1).1
  have h2 : d * x 2 + e ≠ 0 := (hrel 2).1
  have h3 : d * x 3 + e ≠ 0 := (hrel 3).1
  field_simp
