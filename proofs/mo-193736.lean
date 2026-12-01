import OMAStatements.S_mo_193736
import Mathlib

open OMA.S_mo_193736 AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_193736.main := by
  intro S _ G X _ _ ⟨Z, τ, hτ_cat, hτ_orb⟩ Y π hπ_cat
  obtain ⟨ψ, hψ, -⟩ := hπ_cat.2 Z τ hτ_cat.1
  obtain ⟨φ, hφ, -⟩ := hτ_cat.2 Y π hπ_cat.1
  have hψφ : ψ ≫ φ = 𝟙 Y := by
    obtain ⟨u, -, hu⟩ := hπ_cat.2 Y π hπ_cat.1
    have h1 : ψ ≫ φ = u := hu (ψ ≫ φ) (by dsimp only; rw [← Category.assoc, hψ, hφ])
    have h2 : 𝟙 Y = u := hu (𝟙 Y) (Category.comp_id π)
    exact h1.trans h2.symm
  refine ⟨hπ_cat, fun k _ _ s y => ?_⟩
  obtain ⟨x, hx⟩ := hτ_orb k s (y ≫ ψ)
  refine ⟨x, fun x' => ?_⟩
  rw [← hx x']
  constructor
  · intro h
    rw [← hψ, ← Category.assoc, h]
  · intro h
    calc
      x' ≫ π = x' ≫ (τ ≫ φ) := by rw [hφ]
      _ = (x' ≫ τ) ≫ φ := by rw [Category.assoc]
      _ = (y ≫ ψ) ≫ φ := by rw [h]
      _ = y ≫ (ψ ≫ φ) := by rw [Category.assoc]
      _ = y := by rw [hψφ, Category.comp_id]
