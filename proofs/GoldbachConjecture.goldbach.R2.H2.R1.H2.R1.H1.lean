import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H1`

We prove that for every even `n > 50000` and cutoff `D = Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))`,
the weighted L¹ prime-in-AP discrepancy sum over `1 ≤ d ≤ D` coprime to `n` is bounded by
`Real.log D` times the unweighted discrepancy sum over squarefree `3 ≤ d ≤ D` coprime to `n`:
- `d = 1` vanishes because `Real.log 1 = 0`;
- `d = 2` is impossible because `Even n` contradicts `Nat.Coprime 2 n`;
- non-squarefree `d` vanish because `ArithmeticFunction.moebius d = 0`;
- squarefree `d ∈ [3, D]` satisfy `|(μ d : ℝ)| = 1` and `Real.log d ≤ Real.log D`.
-/

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H1 := by
  intro n _ heven
  dsimp only
  let D : ℕ := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S₁ : Finset ℕ := (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n)
  let S₂ : Finset ℕ := (Finset.Icc 3 D).filter (fun d => Squarefree d ∧ Nat.Coprime d n)
  let E : ℕ → ℝ := fun d =>
    |(∑ x ∈ (Finset.Icc 1 (n - 2)).filter
        (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
        Real.log (x : ℝ)) - (n : ℝ) / (Nat.totient d : ℝ)|
  have hsub : S₂ ⊆ S₁ := by
    intro d hd
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨by omega, hd.1.2⟩, hd.2.2⟩
  have hsum_eq :
      (∑ d ∈ S₁, |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) * E d) =
      (∑ d ∈ S₂, |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) * E d) := by
    refine (Finset.sum_subset hsub ?_).symm
    intro d hd₁ hd₂
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc] at hd₁ hd₂
    rcases hd₁ with ⟨⟨hd1, hdD⟩, hcop⟩
    by_cases h1 : d = 1
    · subst h1
      simp
    · by_cases h2 : d = 2
      · subst h2
        obtain ⟨m, rfl⟩ := heven
        have hdvd2 : 2 ∣ Nat.gcd 2 (m + m) := Nat.dvd_gcd (dvd_refl 2) ⟨m, by omega⟩
        rw [hcop.gcd_eq_one] at hdvd2
        have hle : 2 ≤ 1 := Nat.le_of_dvd (by omega) hdvd2
        omega
      · have hnsq : ¬ Squarefree d := by
          intro hsq
          exact hd₂ ⟨⟨by omega, hdD⟩, hsq, hcop⟩
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        simp
  rw [hsum_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun d hd => ?_
  simp only [S₂, Finset.mem_filter, Finset.mem_Icc] at hd
  rcases hd with ⟨⟨hd3, hdD⟩, hsq, _⟩
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    simp
  rw [hmu, one_mul]
  have hlog : Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < d)) (by exact_mod_cast hdD)
  exact mul_le_mul_of_nonneg_right hlog (abs_nonneg _)
