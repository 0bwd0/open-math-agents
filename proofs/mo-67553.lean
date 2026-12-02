import OMAStatements.S_mo_67553

theorem OMA.solution : type_of% @OMA.S_mo_67553.main := by
  constructor
  · intro R _ fx gx a b
    ring
  · intro n hn f g
    let a : ℝ := (∑ j, f j) / n
    let b : ℝ := (∑ j, g j) / n
    change (∑ i, (f i - a) * (g i - b)) / (n : ℝ) =
      (∑ i, f i * g i) / (n : ℝ) - a * b
    have hs : (∑ i, (f i - a) * (g i - b)) =
        (∑ i, f i * g i) - a * (∑ i, g i) - b * (∑ i, f i) + (n : ℝ) * (a * b) := by
      calc
        (∑ i, (f i - a) * (g i - b)) =
            ∑ i, (f i * g i - a * g i - b * f i + a * b) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hn' : (n : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hn)
    rw [hs]
    dsimp [a, b]
    field_simp [hn'] <;> ring
