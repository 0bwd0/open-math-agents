import Mathlib

/-! # Transfinite algorithms
https://mathoverflow.net/questions/356892

Variable-sweep Picard iteration for computing a fixed point. From a nonfixed
point take either one or two sweeps; stop at a fixed point. A schedule is an
arbitrary stream of Boolean choices. The trajectory is padded at a fixed point.
The two runtime clauses say every trajectory stops by omega (its limit is
terminal), and omega is attained (no finite iterate is terminal).
-/
namespace OMA.S_mo_356892

def run {X : Type} (f : X → X) (x : X) (b : ℕ → Bool) : ℕ → X
  | 0 => x
  | n+1 => if b n then f (f (run f x b n)) else f (run f x b n)

theorem main :
    (∀ {X : Type} [MetricSpace X] [CompleteSpace X] [Nonempty X]
      {K : NNReal} (f : X → X), ContractingWith K f →
      ∀ (x : X) (b : ℕ → Bool), ∃ p : X, f p = p ∧
        Filter.Tendsto (run f x b) Filter.atTop (nhds p)) ∧
    (∃ (K : NNReal) (f : ℝ → ℝ) (x : ℝ), ContractingWith K f ∧
      f x ≠ f (f x) ∧ ∀ (b : ℕ → Bool) (n : ℕ),
        f (run f x b n) ≠ run f x b n) := by sorry

end OMA.S_mo_356892
