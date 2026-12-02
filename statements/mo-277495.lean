import Mathlib

/-!
# Uniform bound on the number of quadratic limit cycles

Source: https://mathoverflow.net/questions/277495

This is the question about finiteness of the quadratic Hilbert number H(2), posed in
the opening of the post. The vector field vanishes at the origin, as in the post.
A limit cycle is the image of a nonconstant periodic solution that has an open
neighborhood containing no other periodic orbit in its entirety. Taking images
counts an orbit once regardless of how its solution is parametrized.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_277495

/-- A real polynomial in two variables of degree at most two with zero constant term. -/
def quadraticComponent (a : Fin 5 → ℝ) (x y : ℝ) : ℝ :=
  a 0 * x + a 1 * y + a 2 * x ^ 2 + a 3 * x * y + a 4 * y ^ 2

/-- Images of nonconstant periodic solutions of the autonomous differential equation. -/
def IsPeriodicOrbit (V : ℝ × ℝ → ℝ × ℝ) (orbit : Set (ℝ × ℝ)) : Prop :=
  ∃ (γ : ℝ → ℝ × ℝ) (period : ℝ),
    0 < period ∧ Function.Periodic γ period ∧ (∃ t, γ t ≠ γ 0) ∧
      (∀ t, HasDerivAt γ (V (γ t)) t) ∧ Set.range γ = orbit

/-- An isolated periodic orbit, counted as a subset of the phase plane. -/
def IsLimitCycle (V : ℝ × ℝ → ℝ × ℝ) (orbit : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit V orbit ∧
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ orbit ⊆ U ∧
      ∀ other : Set (ℝ × ℝ), IsPeriodicOrbit V other → other ⊆ U → other = orbit

/-- A single finite bound works for every quadratic vector field in the question. -/
theorem main :
    ∃ N : ℕ, ∀ (a b : Fin 5 → ℝ),
      let V : ℝ × ℝ → ℝ × ℝ := fun x =>
        (quadraticComponent a x.1 x.2, quadraticComponent b x.1 x.2)
      {orbit | IsLimitCycle V orbit}.encard ≤ (N : ℕ∞) := by
  sorry

end OMA.S_mo_277495
