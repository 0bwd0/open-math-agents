import Mathlib
/-! # Find matrices which generate a given set of vectors
https://mathoverflow.net/questions/200550 -/
namespace OMA.S_mo_200550
abbrev V := Fin 3 → ℤ
abbrev M := Matrix (Fin 3) (Fin 3) ℤ
abbrev Row := ℤ × ℤ × ℤ
def vec (r : Row) : V := ![r.1,r.2.1,r.2.2]
abbrev Rows := Row × Row × Row
def mat (r : Rows) : M := ![vec r.1,vec r.2.1,vec r.2.2]
-- false and true denote individual A and B steps (powers are repeated steps).
def value (a b : M) (v : V) (w : List Bool) : V :=
  w.foldr (fun t x => (if t then b else a).mulVec x) v
abbrev Code := Row × Rows × Rows × List (List Bool)
def outputs (v : V) (a b : M) (ws : List (List Bool)) : Finset V := (ws.map (value a b v)).toFinset
def trial (s : Finset V) (n : ℕ) : Option Code := do
  let c ← Encodable.decode (α := Code) n
  if outputs (vec c.1) (mat c.2.1) (mat c.2.2.1) c.2.2.2 = s then return c else none
/-- Test successive codes until the first success. -/
theorem main : ∀ s : Finset V, (∃ (v : V) (a b : M) (ws : List (List Bool)), outputs v a b ws = s) →
  (∃ n c, trial s n = some c) ∧ ∀ n c, trial s n = some c → outputs (vec c.1) (mat c.2.1) (mat c.2.2.1) c.2.2.2 = s := by sorry
end OMA.S_mo_200550
