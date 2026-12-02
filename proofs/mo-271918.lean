import OMAStatements.S_mo_271918
import Mathlib

open OMA.S_mo_271918 in
theorem OMA.solution : type_of% @OMA.S_mo_271918.main := by
  intro n k _ _ f hf
  obtain ⟨m, L, σ, rfl⟩ := hf
  have cover : ∀ x : Fin n → ℝ, ∃ sel : Fin m → Fin k, x ∈ winnerCell n k m L sel := by
    intro x
    refine ⟨fun i => (Finset.exists_max_image Finset.univ (fun j => L i j x)
      Finset.univ_nonempty).choose, fun i j => ?_⟩
    exact (Finset.exists_max_image Finset.univ (fun j => L i j x)
      Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)
  have eqn : ∀ (sel : Fin m → Fin k) (x : Fin n → ℝ), x ∈ winnerCell n k m L sel →
      signedSum n k m L σ x = selectedLinear n k m L σ sel x := by
    intro sel x hx
    have hmax : ∀ i, maxLinear n k (L i) x = L i (sel i) x := by
      intro i
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun j _ => hx i j)
      · exact Finset.le_sup' (fun j => L i j x) (Finset.mem_univ (sel i))
    simp only [signedSum, selectedLinear, hmax, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul]
  have cone : ∀ (sel : Fin m → Fin k) (x : Fin n → ℝ) (c : ℝ), 0 ≤ c →
      x ∈ winnerCell n k m L sel → c • x ∈ winnerCell n k m L sel := by
    intro sel x c hc hx i j
    simp only [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hx i j) hc
  have hom : ∀ (x : Fin n → ℝ) (c : ℝ), 0 ≤ c →
      signedSum n k m L σ (c • x) = c * signedSum n k m L σ x := by
    intro x c hc
    obtain ⟨sel, hs⟩ := cover x
    rw [eqn sel _ (cone sel x c hc hs), eqn sel x hs, map_smul, smul_eq_mul]
  refine ⟨m, L, σ, cover, eqn, cone, ?_, hom⟩
  have := hom 0 0 le_rfl
  simpa using this

