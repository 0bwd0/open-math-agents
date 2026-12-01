import Mathlib
/-! # Kostka Matrix Identity
https://mathoverflow.net/questions/33359
-/
namespace OMA.S_mo_33359
open Finset
abbrev Shape (n : ℕ) := {s : Fin n → Fin (n+1) // Antitone s ∧ ∑ i, (s i : ℕ) = n}
abbrev Counts (n : ℕ) := Fin n → Fin n → Fin (n+1)
/-- Row multiplicities of a semistandard tableau: sorted rows are implicit. The last inequality puts every entry below a strictly smaller entry. -/
def Valid {n : ℕ} (s t : Shape n) (a : Counts n) : Prop :=
  (∀ i, ∑ j, (a i j : ℕ) = s.val i) ∧ (∀ j, ∑ i, (a i j : ℕ) = t.val j) ∧
  (∀ i j, j < i → a i j = 0) ∧
  ∀ (i k : Fin n) (h : i.val+1 < n), ∑ j with j ≤ k, (a ⟨i.val+1, h⟩ j : ℕ) ≤ ∑ j with j < k, (a i j : ℕ)
noncomputable def K (n : ℕ) : Matrix (Shape n) (Shape n) ℤ := by
  classical
  exact fun s t => ((Finset.univ.filter (Valid s t)).card : ℤ)
/-- Alternating strict tableau chains (a power of K-I counts decorated chains). -/
noncomputable def chains (n m : ℕ) : Matrix (Shape n) (Shape n) ℤ := by
  classical
  exact (-(K n - 1))^m
noncomputable def inverseChains (n : ℕ) := ∑ m ∈ Finset.range (n*n+1), chains n m
/-- Move the last strict edge across the cut between inverse chain and final tableau. The Boolean records whether the final factor is strict. -/
def toggle : ℕ × Bool → ℕ × Bool
  | (m,true) => (m+1,false)
  | (m+1,false) => (m,true)
  | (0,false) => (0,false)
noncomputable def term (n : ℕ) (p : ℕ × Bool) :=
  if p.2 then chains n p.1 * (K n - 1) else chains n p.1
theorem main : ∀ n : ℕ, 0 < n → (∀ p, toggle (toggle p) = p ∧ (p ≠ (0,false) → term n (toggle p) = - term n p)) ∧ inverseChains n = (K n)⁻¹ ∧ inverseChains n * K n = 1 := by sorry
end OMA.S_mo_33359
