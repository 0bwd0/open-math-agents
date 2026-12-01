import Mathlib
/-! # Smooth bivariate functions identifiable under permutations
https://mathoverflow.net/questions/206959 -/
namespace OMA.S_mo_206959
noncomputable section
abbrev Sq := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1
def Graphon (f : ℝ × ℝ → ℝ) : Prop := ContDiffOn ℝ (⊤ : WithTop ℕ∞) f Sq ∧ (∀ p ∈ Sq, f p ∈ Set.Icc 0 1) ∧ (∀ x y : ℝ, f (x,y) = f (y,x)) ∧ ∃ p ∈ Sq, ∃ q ∈ Sq, f p ≠ f q
def obs {n : ℕ} (f : ℝ × ℝ → ℝ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ := fun i j => f ((((σ i).val : ℝ)+1)/n, (((σ j).val : ℝ)+1)/n)
def family (a : ℝ) (p : ℝ × ℝ) := a * (p.1+p.2)/2
theorem main : ∀ n : ℕ, 0 < n → (∃ f g, Graphon f ∧ Graphon g ∧ (∃ p ∈ Sq, f p ≠ g p) ∧ ∀ σ : Equiv.Perm (Fin n), obs f σ = obs g σ) ∧ ((∀ a ∈ Set.Ioc (0:ℝ) 1, Graphon (family a)) ∧ ∀ a ∈ Set.Ioc (0:ℝ) 1, ∀ b ∈ Set.Ioc (0:ℝ) 1, ∀ σ τ : Equiv.Perm (Fin n), obs (family a) σ = obs (family b) τ → a = b) := by sorry
end
end OMA.S_mo_206959
