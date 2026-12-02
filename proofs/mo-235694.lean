import OMAStatements.S_mo_235694
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_235694.main) := by
  intro h
  have h1 := (@h (Multiplicative ℤ) _ (Topology.upperSet (Multiplicative ℤ))).1
  have hl : ∀ g : Multiplicative ℤ,
      @Continuous _ _ (Topology.upperSet _) (Topology.upperSet _) (fun x => g * x) := by
    intro g
    rw [@continuous_def]
    intro s hs a b hab ha
    exact hs (by have h0 : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := hab; change Multiplicative.toAdd g + Multiplicative.toAdd a ≤ Multiplicative.toAdd g + Multiplicative.toAdd b; omega) ha
  have hr : ∀ g : Multiplicative ℤ,
      @Continuous _ _ (Topology.upperSet _) (Topology.upperSet _) (fun x => x * g) := by
    intro g
    rw [@continuous_def]
    intro s hs a b hab ha
    exact hs (by have h0 : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := hab; change Multiplicative.toAdd a + Multiplicative.toAdd g ≤ Multiplicative.toAdd b + Multiplicative.toAdd g; omega) ha
  have hi := h1 hl hr
  rw [@continuous_def] at hi
  have ho : @IsOpen _ (Topology.upperSet (Multiplicative ℤ)) (Set.Ici 1) := isUpperSet_Ici 1
  have := hi _ ho
  have hm : (1 : Multiplicative ℤ) ∈ (fun x : Multiplicative ℤ => x⁻¹) ⁻¹' Set.Ici 1 := by simp
  have hle : (1 : Multiplicative ℤ) ≤ Multiplicative.ofAdd 1 := by decide
  have h2 := this hle hm
  simp at h2
  exact absurd h2 (by decide)
