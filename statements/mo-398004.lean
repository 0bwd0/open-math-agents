import Mathlib.Data.Real.Basic

/-!
# A pure stationary equilibrium for the two-player chip game

Source: https://mathoverflow.net/questions/398004

This answers the two-player part of the question for every winning threshold.
A player at a positive nonterminal pot bets one chip when the pot is one
and otherwise bets all but one. The coin adds or removes the bet with
equal probability. At zero the most recent mover loses; at the threshold
both players win. Turn is part of the state.

For any pair of policies the loss probabilities solve the finite backward
equations. Absorption follows, for example, from a block of goal consecutive
heads, since a legal positive bet increases the pot on each head. The theorem
gives closed recursive values under the proposed equilibrium and bounds the
exact losses after any unilateral legal stationary change, from every pot
and either turn. For pots at least two, the recursion follows the string of
heads up to the first tail, which resets the pot to one.
-/


namespace OMA.S_mo_398004

/-- The two weights of the first tails event, according to whose turn follows it,
whenever the pot starts at least two and the players bet all but one. -/
noncomputable def resetWeights (goal pot : ℕ) : ℝ × ℝ :=
  if 2 ≤ pot ∧ pot < goal then
    let next := resetWeights goal (2 * pot - 1)
    ((1 + next.2) / 2, next.1 / 2)
  else (0, 0)
termination_by goal - pot
decreasing_by omega

noncomputable def unitLoss (goal : ℕ) : ℝ × ℝ :=
  let r := resetWeights goal 2
  let d := (2 - r.1) ^ 2 - r.2 ^ 2
  ((2 - r.1) / d, r.2 / d)

def allButOne (pot : ℕ) : ℕ := if pot ≤ 1 then 1 else pot - 1

noncomputable def toMoveLoss (goal pot : ℕ) : ℝ :=
  if pot = 1 then (unitLoss goal).1
  else (resetWeights goal pot).1 * (unitLoss goal).2 +
    (resetWeights goal pot).2 * (unitLoss goal).1

noncomputable def otherLoss (goal pot : ℕ) : ℝ :=
  if pot = 0 then 1
  else if pot = 1 then (unitLoss goal).2
  else (resetWeights goal pot).1 * (unitLoss goal).1 +
    (resetWeights goal pot).2 * (unitLoss goal).2

/-- Bellman equations for the loss probability of the focal player, indexed by
whether the focal player moves next or waits for the other player's turn. -/
structure LossEquations (goal : ℕ) (self opponent : ℕ → ℕ)
    (moveLoss waitLoss : ℕ → ℝ) : Prop where
  move_zero : moveLoss 0 = 0
  wait_zero : waitLoss 0 = 1
  at_goal : ∀ x, goal ≤ x → moveLoss x = 0 ∧ waitLoss x = 0
  moving : ∀ x, 1 ≤ x → x < goal →
    moveLoss x = (waitLoss (x - self x) + waitLoss (x + self x)) / 2
  waiting : ∀ x, 1 ≤ x → x < goal →
    waitLoss x = (moveLoss (x - opponent x) + moveLoss (x + opponent x)) / 2

theorem main : ∀ goal : ℕ, 2 ≤ goal →
    LossEquations goal allButOne allButOne (toMoveLoss goal) (otherLoss goal) ∧
    ∀ self : ℕ → ℕ, (∀ x, 1 ≤ x → x < goal → 1 ≤ self x ∧ self x ≤ x) →
      ∃! losses : (ℕ → ℝ) × (ℕ → ℝ),
        LossEquations goal self allButOne losses.1 losses.2 ∧
        ∀ x, toMoveLoss goal x ≤ losses.1 x ∧ otherLoss goal x ≤ losses.2 x := by
  sorry

end OMA.S_mo_398004
