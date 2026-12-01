import Mathlib
/-! # Polyhedral structure of functions writable as a finite signed sum of max of linear functions
https://mathoverflow.net/questions/271918 -/
namespace OMA.S_mo_271918
abbrev V (n : ℕ) := Fin n → ℝ
abbrev Form (n : ℕ) := V n →ₗ[ℝ] ℝ
noncomputable def peak {n t : ℕ} [NeZero t] (L : Fin t → Form n) (x : V n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => L j x)
noncomputable def signedSum {n k m : ℕ} [NeZero k] (s : Fin m → ℝ) (L : Fin m → Fin k → Form n) (x : V n) : ℝ := ∑ i, s i * peak (L i) x
 def cell {n k m : ℕ} (L : Fin m → Fin k → Form n) (a : Fin m → Fin k) : Set (V n) := {x | ∀ i j, L i j x ≤ L i (a i) x}
noncomputable def slope {n k m : ℕ} (s : Fin m → ℝ) (L : Fin m → Fin k → Form n) (a : Fin m → Fin k) : Form n := ∑ i, s i • L i (a i)
theorem main : ∀ (n k : ℕ) [NeZero n] [NeZero k] (m : ℕ) (s : Fin m → ℝ) (_ : ∀ i, s i = 1 ∨ s i = -1) (L : Fin m → Fin k → Form n),
  (∀ x, ∃ a, x ∈ cell L a) ∧
  (∀ a x, x ∈ cell L a → signedSum s L x = slope s L a x) ∧
  (k = 2 → ∃ p : Form n, ∀ x, signedSum s L x - signedSum s L (-x) = p x) ∧
  (∀ d : ℝ, d = 1 ∨ d = -1 →
    ((∃ (t : ℕ) (_ : NeZero t) (P : Fin t → Form n), ∀ x, d * signedSum s L x = peak P x) ↔
     ∀ a, ∃ p : Form n, (∀ x ∈ cell L a, p x = d * slope s L a x) ∧
       ∀ b x, x ∈ cell L b → p x ≤ d * slope s L b x)) := by sorry
end OMA.S_mo_271918
