import Mathlib

/-! # Number of surjections of a given complexity
Source: https://mathoverflow.net/questions/302098
-/
namespace OMA.S_mo_302098

abbrev A (n : ℕ) := Fin n

def project {n} (i j : A n) (w : List (A n)) := w.filter (fun a => decide (a = i ∨ a = j))

/-- Length after collapsing constant runs. -/
def runs {n} : List (A n) → ℕ
  | [] => 0
  | a :: w => runs w + (if w.head? = some a then 0 else 1)

structure State (n : ℕ) where
  seen : Finset (A n)
  first : A n → A n → Option (A n)
  blocks : A n → A n → ℕ

def emptyS (n : ℕ) : State n := ⟨∅, fun _ _ => none, fun _ _ => 0⟩

def step {n} (a : A n) (s : State n) : State n :=
  ⟨insert a s.seen, fun i j => if a = i ∨ a = j then some a else s.first i j,
   fun i j => if a = i ∨ a = j then s.blocks i j + (if s.first i j = some a then 0 else 1) else s.blocks i j⟩

def accept {n} (c : ℕ) (s : State n) : ℕ :=
  if s.seen = Finset.univ ∧ ∀ i j, i < j → s.blocks i j - 1 ≤ c then 1 else 0

/-- Repeated application of the one-letter transfer operator. -/
def transfer {n} : ℕ → (State n → ℕ) → State n → ℕ
  | 0, F => F
  | m+1, F => transfer m (fun s => ∑ a : A n, F (step a s))

theorem main : ∀ n k c : ℕ,
  (Finset.univ.filter (fun f : Fin (n+k) → A n => (∀ a, ∃ t, f t = a) ∧
    ∀ i j : A n, i < j → runs (project i j (List.ofFn f)) - 1 ≤ c)).card =
    transfer (n+k) (accept c) (emptyS n) := by sorry

end OMA.S_mo_302098
