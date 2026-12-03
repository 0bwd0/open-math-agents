import OMAStatements.S_arxiv_2308_02649
import Mathlib

open OMA.S_arxiv_2308_02649

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_02649.main := by
  intro n σ hσ i hi
  have hrev_ne : ∀ x : Fin (2 * n), Fin.rev x ≠ x := by
    intro x h
    have := congrArg Fin.val h
    simp only [Fin.val_rev] at this
    omega
  have hrev_val : ∀ x : Fin (2 * n), (Fin.rev x : ℕ) + (x : ℕ) = 2 * n - 1 := by
    intro x
    simp only [Fin.val_rev]
    omega
  suffices hpair : σ (Fin.rev i) = Fin.rev (σ i) by
    rw [hpair]
    have := hrev_val (σ i)
    omega
  by_contra hne
  let a : Fin (2 * n) := σ i
  let μ : Fin (2 * n) → ℤ := fun x =>
    if x = a then 1 else if x = Fin.rev a then -1 else 0
  have hμ : μ ∈ X0 n := by
    refine ⟨0, fun j _ => ?_⟩
    dsimp only [μ]
    by_cases hj1 : j = a
    · subst hj1
      have hne1 : Fin.rev a ≠ a := hrev_ne a
      simp [hne1]
    · by_cases hj2 : j = Fin.rev a
      · subst hj2
        have hne1 : Fin.rev a ≠ a := hrev_ne a
        simp [hne1, Fin.rev_rev]
      · have hne3 : Fin.rev j ≠ a := fun h => hj2 (by rw [← h, Fin.rev_rev])
        have hne4 : Fin.rev j ≠ Fin.rev a := fun h => hj1 (Fin.rev_injective h)
        simp [hj1, hj2, hne3, hne4]
  obtain ⟨w, hw⟩ := hσ μ hμ
  have hw_i := hw i hi
  have hact_i : act σ μ i = 1 := by simp [act, μ, a]
  have hact_revi : act σ μ (Fin.rev i) = 0 := by
    have h1 : σ (Fin.rev i) ≠ a := fun h => hrev_ne i (σ.injective h)
    have h2 : σ (Fin.rev i) ≠ Fin.rev a := hne
    simp [act, μ, h1, h2]
  have hw1 : w = 1 := by linarith
  let y : Fin (2 * n) := σ.symm (Fin.rev a)
  have hy_act : act σ μ y = -1 := by
    have hne1 : Fin.rev a ≠ a := hrev_ne a
    simp [act, μ, y, hne1]
  have hy_ne_i : y ≠ i := by
    intro h
    have := congrArg σ h
    simp [y, a] at this
    exact hrev_ne (σ i) this
  have hy_ne_revi : y ≠ Fin.rev i := by
    intro h
    have := congrArg σ h
    simp [y] at this
    exact hne this.symm
  have hrevy_ne_i : Fin.rev y ≠ i := fun h => hy_ne_revi (by rw [← h, Fin.rev_rev])
  have hrevy_act : act σ μ (Fin.rev y) = 0 := by
    have h1 : σ (Fin.rev y) ≠ a := fun h => hrevy_ne_i (σ.injective h)
    have h2 : σ (Fin.rev y) ≠ Fin.rev a := fun h => hrev_ne y (by
      apply σ.injective; simpa [y] using h)
    simp [act, μ, h1, h2]
  by_cases hylt : (y : ℕ) < n
  · have hwy := hw y hylt
    linarith
  · have hrev_lt : (Fin.rev y : ℕ) < n := by
      simp only [Fin.val_rev]; omega
    have hwy := hw (Fin.rev y) hrev_lt
    rw [Fin.rev_rev] at hwy
    linarith
