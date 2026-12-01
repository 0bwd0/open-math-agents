import Mathlib
/-! # A few questions on Feller processes
https://mathoverflow.net/questions/457054

The two-ended compactification as a path-space target (Q1').
-/
namespace OMA.S_mo_457054
open Filter Set Topology

def Cadlag {Y : Type*} [TopologicalSpace Y] (p : NNReal → Y) : Prop :=
  (∀ t, ContinuousWithinAt p (Ici t) t) ∧
  ∀ t > 0, ∃ l, Tendsto p (𝓝[<] t) (𝓝 l)

theorem main : ∃ q : StoneCech ℝ → EReal, Continuous q ∧
    (∀ x : ℝ, q (stoneCechUnit x) = (x : EReal)) ∧
    (∀ z, z ∉ range (stoneCechUnit : ℝ → StoneCech ℝ) → q z = ⊥ ∨ q z = ⊤) ∧
    ∀ p : NNReal → StoneCech ℝ, Cadlag p → Cadlag (q ∘ p) := by sorry
end OMA.S_mo_457054
