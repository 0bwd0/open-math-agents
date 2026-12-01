import Mathlib

/-! # Probability of having complete conversion in a box of three different object types
https://mathoverflow.net/questions/301340

The coordinates are A,B,C,AB,BC,CA,ABC. The six indices denote the reactions
in the order in the question. `trial` counts every pair draw, including null
interactions. `answer` is a finite recursion using only effective reactions.
-/
namespace OMA.S_mo_301340
open Filter Topology
structure Box where
  a : ℕ
  b : ℕ
  c : ℕ
  ab : ℕ
  bc : ℕ
  ca : ℕ
  abc : ℕ

def size (s : Box) := s.a+s.b+s.c+s.ab+s.bc+s.ca+s.abc

def pairs (s : Box) : Fin 6 → ℕ := ![s.a*s.b, s.b*s.c, s.c*s.a, s.ab*s.c, s.bc*s.a, s.ca*s.b]

def next (s : Box) : Fin 6 → Box := ![
  {s with a := s.a-1, b := s.b-1, ab := s.ab+1},
  {s with b := s.b-1, c := s.c-1, bc := s.bc+1},
  {s with c := s.c-1, a := s.a-1, ca := s.ca+1},
  {s with ab := s.ab-1, c := s.c-1, abc := s.abc+1},
  {s with bc := s.bc-1, a := s.a-1, abc := s.abc+1},
  {s with ca := s.ca-1, b := s.b-1, abc := s.abc+1}]

def active (s : Box) := ∑ i, pairs s i

def idle (s : Box) := (size s).choose 2 - active s

def initial (n : ℕ) : Box := ⟨n,n,n,0,0,0,0⟩

noncomputable def win (n : ℕ) (s : Box) : ℝ := if size s = n ∧ s.abc = n then 1 else 0

noncomputable def flux (f : Box → ℝ) (s : Box) : ℝ := ∑ i, pairs s i * f (next s i)

noncomputable def trial (n : ℕ) : ℕ → Box → ℝ
  | 0 => win n
  | t+1 => fun s => if active s = 0 then win n s else
      (idle s * trial n t s + flux (trial n t) s) / (idle s + active s : ℝ)

noncomputable def answer (n : ℕ) : ℕ → Box → ℝ
  | 0 => win n
  | k+1 => fun s => if active s = 0 then win n s else flux (answer n k) s / active s

theorem main : ∀ n : ℕ, 0 < n → Tendsto (fun t => trial n t (initial n)) atTop
    (𝓝 (answer n (3*n) (initial n))) := by sorry
end OMA.S_mo_301340
