import Mathlib

/-! # Finite Idempotent Semirings (Dioids)
https://mathoverflow.net/questions/40022

Table-counting upper bounds up to simultaneous relabeling. An ordering of
an n-element carrier is specified by assigning its elements distinct ranks.
-/
namespace OMA.S_mo_40022

abbrev Op (n : ℕ) := Fin n → Fin n → Fin n
abbrev Tables (n : ℕ) := Op n × Op n

def Dioid {n : ℕ} (t : Tables n) : Prop :=
  let a := t.1
  let m := t.2
  (∀ x y z, a (a x y) z = a x (a y z)) ∧
  (∀ x y, a x y = a y x) ∧ (∀ x, a x x = x) ∧
  (∀ x y z, m (m x y) z = m x (m y z)) ∧
  (∀ x y z, m x (a y z) = a (m x y) (m x z)) ∧
  (∀ x y z, m (a x y) z = a (m x z) (m y z)) ∧
  ∃ zero one, (∀ x, a zero x = x) ∧ (∀ x, m zero x = zero ∧ m x zero = zero) ∧
    (∀ x, m one x = x ∧ m x one = x)

def MaxAddition {n : ℕ} (t : Tables n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ x y, e (t.1 x y) = max (e x) (e y)

def Relabel {n : ℕ} (s t : Tables n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), (∀ x y, e (s.1 x y) = t.1 (e x) (e y)) ∧
    (∀ x y, e (s.2 x y) = t.2 (e x) (e y))

abbrev Classes {n : ℕ} (P : Tables n → Prop) :=
  Quot (fun s t : Subtype P => Relabel s.val t.val)

theorem main : ∀ n : ℕ, 1 ≤ n →
    Nat.card (Classes (@Dioid n)) ≤ n ^ (2 * n^2) ∧
    Nat.card (Classes (fun t : Tables n => Dioid t ∧ MaxAddition t)) ≤
      n.factorial * n ^ (n^2) := by sorry

end OMA.S_mo_40022
