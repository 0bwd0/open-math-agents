import Mathlib

/-!
# Is there an easy way to convert a non-deterministic optimal policy to a deterministic optimal policy for a given MDP?
[Source](https://mathoverflow.net/questions/233773)
-/

namespace OMA.S_mo_233773

/-- A finite discounted Markov Decision Process with state space `S` and action space `A`. -/
structure DiscountedMDP (S A : Type*) [Fintype S] [Fintype A] where
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, ∑ s' : S, trans s a s' = 1
  reward : S → A → ℝ
  γ : ℝ
  γ_nonneg : 0 ≤ γ
  γ_lt_one : γ < 1

/-- A stationary (possibly randomized) policy assigning a probability distribution over actions
to each state. -/
structure Policy (S A : Type*) [Fintype A] where
  prob : S → A → ℝ
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  prob_sum : ∀ s, ∑ a : A, prob s a = 1

/-- Convert a deterministic action map `d : S → A` into a stationary deterministic policy. -/
noncomputable def Policy.det {S A : Type*} [Fintype A] [DecidableEq A] (d : S → A) : Policy S A where
  prob s a := if a = d s then 1 else 0
  prob_nonneg s a := by split_ifs <;> norm_num
  prob_sum s := by simp

/-- The expected reward at step `t` starting from state `s` under policy `π`. -/
noncomputable def expectedRewardStep {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) (π : Policy S A) : ℕ → S → ℝ
  | 0, s => ∑ a : A, π.prob s a * M.reward s a
  | t + 1, s => ∑ a : A, π.prob s a * ∑ s' : S, M.trans s a s' * expectedRewardStep M π t s'

/-- The discounted value function of a stationary policy `π`. -/
noncomputable def valueFn {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) (π : Policy S A) (s : S) : ℝ :=
  ∑' t : ℕ, M.γ ^ t * expectedRewardStep M π t s

/-- A stationary policy `π` is optimal if its value function dominates that of every stationary
policy at every state. -/
def IsOptimal {S A : Type*} [Fintype S] [Fintype A]
    (M : DiscountedMDP S A) (π : Policy S A) : Prop :=
  ∀ (π' : Policy S A) (s : S), valueFn M π' s ≤ valueFn M π s

theorem main :
    ∀ {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] [DecidableEq A]
      (M : DiscountedMDP S A) (π : Policy S A),
      IsOptimal M π →
      (∃ d : S → A, ∀ s, 0 < π.prob s (d s)) ∧
      ∀ d : S → A, (∀ s, 0 < π.prob s (d s)) →
        IsOptimal M (Policy.det d) ∧ valueFn M (Policy.det d) = valueFn M π := by
  sorry

end OMA.S_mo_233773
