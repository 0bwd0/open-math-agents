import Mathlib

/-!
# Can the primes be random for linear-time selection from their past?

Source: https://mathoverflow.net/questions/233818
Credit: @ashikul

The question asks whether formal Conjecture 2 has a counterexample. We state
that side of the question, using the displayed sum of logarithms. In the
source comments the random-model prediction uses reciprocal logarithms.
The distinction matters, although an admissible set of composite integers
would give a counterexample with either normalization.

We use deterministic multitape Turing machines on binary input. Reading,
writing, and moving one cell per tape costs one step. An oracle call branches
on the primality of a binary integer strictly less than the original input.
-/

namespace OMA.S_mo_233818

open Filter
open scoped Topology BigOperators

abbrev Cell := Option Bool
abbrev BinaryTape := Turing.Tape Cell

/-- Most significant bit first, with one zero digit for zero. -/
def binary (n : ℕ) : List Bool :=
  if n = 0 then [false] else n.bits.reverse

/-- Finite control can inspect only the symbols at the current heads. -/
inductive Instruction (Q T : Type) where
  | halt (answer : Bool)
  | advance (state : Q) (symbols : T → Cell) (moves : T → Option Turing.Dir)
  | ask (tape : T) (yes no : Q)

structure Machine where
  states : ℕ
  tapes : ℕ
  initial : Fin states
  inputTape : Fin tapes
  transition : Fin states → (Fin tapes → Cell) → Instruction (Fin states) (Fin tapes)

def writeMove (a : Cell) (d : Option Turing.Dir) (t : BinaryTape) : BinaryTape :=
  match d with
  | none => t.write a
  | some dir => (t.write a).move dir

/-- A query word begins at the head of the designated tape and ends at its
first blank. Other cells are available as work space. -/
def holdsWord (t : BinaryTape) (w : List Bool) : Prop :=
  (∀ i : Fin w.length, t.nth (i.val : ℤ) = some (w.get i)) ∧
    t.nth (w.length : ℤ) = none

/-- Returning a Boolean within the given number of machine steps.
An attempted oracle query about the present or future input has no run. -/
def runsWithin (M : Machine) (n : ℕ) (answer : Bool) :
    ℕ → Fin M.states → (Fin M.tapes → BinaryTape) → Prop
  | 0, _, _ => False
  | fuel + 1, state, tapes =>
    match M.transition state (fun i => (tapes i).head) with
    | .halt b => b = answer
    | .advance q symbols moves =>
      runsWithin M n answer fuel q (fun i => writeMove (symbols i) (moves i) (tapes i))
    | .ask i yes no =>
      ∃ k : ℕ, k < n ∧ holdsWord (tapes i) (binary k) ∧
        runsWithin M n answer fuel (if k.Prime then yes else no) tapes

def initialTapes (M : Machine) (n : ℕ) (i : Fin M.tapes) : BinaryTape :=
  Turing.Tape.mk₁ (if i = M.inputTape then (binary n).map some else [])

/-- One fixed machine decides membership for every input. The time bound
is linear in its bit length, allowing a constant startup cost. -/
def LinearPrimeSelectable (A : Set ℕ) : Prop :=
  ∃ (M : Machine) (C : ℕ), ∀ n : ℕ, ∃ b : Bool,
    runsWithin M n b (C * ((binary n).length + 1)) M.initial (initialTapes M n) ∧
    (b = true ↔ n ∈ A)

noncomputable def selectedUpTo (A : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun m => m ∈ A)

/-- The limiting density is relative to the selected integers. -/
def LocallyBalanced (A : Set ℕ) : Prop := by
  classical
  exact ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) →
    Tendsto (fun N : ℕ =>
      (((selectedUpTo A N).filter (fun m => ∀ p ∈ P, ¬ p ∣ m)).card : ℝ) /
        ((selectedUpTo A N).card : ℝ)) atTop
      (𝓝 (∏ p ∈ P, (1 - 1 / (p : ℝ))))

/-- The source counts primes strictly below N and sums weights through N. -/
noncomputable def primeRatio (A : Set ℕ) (N : ℕ) : ℝ := by
  classical
  exact (((selectedUpTo A (N - 1)).filter Nat.Prime).card : ℝ) /
    (∑ m ∈ selectedUpTo A N, Real.log (m : ℝ))

/-- Does the source's Conjecture 2 admit a counterexample? -/
theorem main : ∃ A : Set ℕ, LinearPrimeSelectable A ∧ A.Infinite ∧
    LocallyBalanced A ∧ ¬ Tendsto (primeRatio A) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_233818
