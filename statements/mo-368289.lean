import Mathlib
/-! Is A small on a large subdomain if it is small on bounded functions?
https://mathoverflow.net/questions/368289 -/
namespace OMA.S_mo_368289
noncomputable def ip {n : ℕ} (f g : Fin n → ℝ) : ℝ := (∑ i, f i * g i) / n
noncomputable def cut {n : ℕ} (Y : Finset (Fin n)) (f : Fin n → ℝ) (i : Fin n) : ℝ := if i ∈ Y then 0 else f i
theorem main : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (K α : ℝ), 0 < K → 0 ≤ α →
    ∀ A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), (∀ f g, ip f (A g) = ip (A f) g) →
    (∀ f, ip (A f) (A f) ≤ ip f f) →
    (∀ f, ip f f = 1 → (∀ i, |f i| ≤ K) → |ip f (A f)| ≤ α) →
    ∃ Y : Finset (Fin n), (Y.card : ℝ) / n ≤ C / K ∧
      ∀ f, ip f f = 1 → |ip (cut Y f) (A (cut Y f))| ≤ 10 * α := by sorry
end OMA.S_mo_368289
