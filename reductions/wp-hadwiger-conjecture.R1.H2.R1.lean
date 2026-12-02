import OMAReductions.R_wp_hadwiger_conjecture_R1

-- Credit: @Oceanswave

/-!
# Positive homothety-translation normalization for the Hadwiger covering conjecture

Reduces `OMA.R_wp_hadwiger_conjecture_R1.H2` (the Levi-Hadwiger covering conjecture in dimensions
`n ≥ 3`) to convex bodies `K ⊆ ℝ^n` containing the closed unit ball `Metric.closedBall 0 1`.

* `H1` (homothety-translation centering): any compact convex set `K ⊆ ℝ^n` with nonempty interior
  can be mapped by an invertible positive homothety-translation to a compact convex set `K'`
  containing the closed unit ball at the origin, preserving both `CoveredBy · m` (for all `m`)
  and `IsParallelepiped`.
* `H2`: the Hadwiger covering conjecture in dimensions `n ≥ 3` restricted to compact convex bodies
  containing the closed unit ball `Metric.closedBall 0 1` (removing the `(interior K).Nonempty`
  assumption).
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ (n : ℕ) (K : Set (Fin n → ℝ)), IsCompact K → Convex ℝ K → (interior K).Nonempty →
    ∃ K' : Set (Fin n → ℝ), IsCompact K' ∧ Convex ℝ K' ∧
      Metric.closedBall (0 : Fin n → ℝ) 1 ⊆ K' ∧
      (∀ m : ℕ, OMA.S_wp_hadwiger_conjecture.CoveredBy K' m ↔
        OMA.S_wp_hadwiger_conjecture.CoveredBy K m) ∧
      (OMA.S_wp_hadwiger_conjecture.IsParallelepiped K' ↔
        OMA.S_wp_hadwiger_conjecture.IsParallelepiped K)

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    Metric.closedBall (0 : Fin n → ℝ) 1 ⊆ K →
      OMA.S_wp_hadwiger_conjecture.CoveredBy K (2 ^ n) ∧
        (¬ OMA.S_wp_hadwiger_conjecture.CoveredBy K (2 ^ n - 1) ↔
          OMA.S_wp_hadwiger_conjecture.IsParallelepiped K)

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1.H2 := by
  intro h1 h2 n hn K hcomp hconv hint
  obtain ⟨K', hcomp', hconv', hball, hcov, hpar⟩ := h1 n K hcomp hconv hint
  obtain ⟨hc2, hiff⟩ := h2 n hn K' hcomp' hconv' hball
  exact ⟨(hcov (2 ^ n)).mp hc2, by rw [← hcov (2 ^ n - 1), ← hpar]; exact hiff⟩

end OMA.R_wp_hadwiger_conjecture_R1_H2_R1
