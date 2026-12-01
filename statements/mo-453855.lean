import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.Inv
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Expected completion time for the parallel exam queue

Source: https://mathoverflow.net/questions/453855

A state records how many exams each person has passed. Everyone decides whether
to attempt an exam from the state at the start of the time step. A person can
attempt the next exam if it has not already passed all exams and the person in
front has passed strictly more exams. The first person has no predecessor.
Passes are independent fair Bernoulli trials. This is the parallel update in
the question's three-person example, including its distinction between waiting
and retrying an exam.

The tail-sum expression `expectedSteps` is the expected first completion time.
The proposed exact computation is a finite rational recursion on the number of
exams left to pass. In a nonabsorbing state, the recursion eliminates the
holding probability before recursing only on strictly progressed states. This
states an exact all-`n` calculation without computing or inverting an absorbing
chain's entire transition matrix.
-/

namespace OMA.S_mo_453855

open scoped BigOperators ENNReal

abbrev State (n : ℕ) := Fin n → Fin (n + 1)
abbrev Outcomes (n : ℕ) := Fin n → Bool

/-- The total number of exams left is bounded by `n * n`. -/
def initial (n : ℕ) : State n := fun _ => 0

abbrev complete {n : ℕ} (state : State n) : Prop :=
  ∀ person, (state person).val = n

abbrev canAttempt {n : ℕ} (state : State n) (person : Fin n) : Prop :=
  (state person).val < n ∧
    (person.val = 0 ∨
      ∃ predecessor : Fin n, predecessor.val + 1 = person.val ∧
        state person < state predecessor)

/-- Every successful eligible person advances once from the same old state. -/
def advance {n : ℕ} (state : State n) (outcome : Outcomes n) : State n :=
  fun person =>
    if h : canAttempt state person ∧ outcome person = true then
      ⟨(state person).val + 1, Nat.succ_lt_succ h.1.1⟩
    else
      state person

def run {n t : ℕ} (outcomes : Fin t → Outcomes n) : State n :=
  (List.ofFn outcomes).foldl advance (initial n)

/-- The fair coin for each person is sampled even if that person has to wait. -/
noncomputable def survival (n t : ℕ) : ℝ≥0∞ :=
  ((Finset.univ.filter fun outcomes : Fin t → Outcomes n => ¬ complete (run outcomes)).card :
    ℝ≥0∞) / (2 : ℝ≥0∞) ^ (n * t)

noncomputable def expectedSteps (n : ℕ) : ℝ≥0∞ :=
  ∑' t : ℕ, survival n t

def progressed {n : ℕ} (state : State n) : Finset (Outcomes n) :=
  Finset.univ.filter fun outcome => advance state outcome ≠ state

/-- Each progressed outcome is counted with its full multiplicity. -/
def remainingTime {n : ℕ} : ℕ → State n → ℚ
  | 0, _ => 0
  | fuel + 1, state =>
    if complete state then 0 else
      ((2 : ℚ) ^ n + ∑ outcome ∈ progressed state, remainingTime fuel (advance state outcome)) /
        (progressed state).card

theorem main :
    ∀ n : ℕ, expectedSteps n = ENNReal.ofReal (remainingTime (n * n) (initial n) : ℝ) := by
  sorry

end OMA.S_mo_453855
