import Mathlib
/-! # Counting a Modified Class of Standard Young Tableau
https://mathoverflow.net/questions/186958

Count by a subset dynamic program: `s` consists of boxes already filled with the smallest entries.
-/
namespace OMA.S_mo_186958
abbrev Cell {n : ℕ} (l : Fin n → ℕ) := (i : Fin n) × Fin (l i)
abbrev Box {n : ℕ} (l : Fin n → ℕ) := Option (Cell l)
/-- `none` is the attached box. -/
def before {n : ℕ} {l : Fin n → ℕ} (r : Fin n) : Box l → Box l → Prop
  | some a, some b => (a.1 = b.1 ∧ a.2.val < b.2.val) ∨ (a.2.val = b.2.val ∧ a.1 < b.1)
  | some a, none => a.1 = r ∧ a.2.val + 1 = l r
  | none, _ => False
noncomputable section
open Classical in
def ways {A : Type} [Fintype A] (R : A → A → Prop) (s : Finset A) : ℕ → ℕ
  | 0 => 1
  | k+1 => ∑ a : A, if a ∉ s ∧ (∀ b, R b a → b ∈ s) then ways R (insert a s) k else 0
/-- Read boxes in order of increasing entry (the inverse of the filling). -/
def Valid {A : Type} {k : ℕ} (R : A → A → Prop) (f : Fin k → A) := Function.Bijective f ∧ ∀ i j, R (f i) (f j) → i < j
open Classical in
theorem main : ∀ {n : ℕ} (l : Fin n → ℕ), Antitone l → (∀ i, 0 < l i) → ∀ r : Fin n,
  Fintype.card {f : Fin (Fintype.card (Box l)) → Box l // Valid (before r) f} = ways (A := Box l) (before r) ∅ (Fintype.card (Box l)) := by sorry
end
end OMA.S_mo_186958
