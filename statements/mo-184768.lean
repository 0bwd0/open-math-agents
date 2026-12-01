import Mathlib
/-! # Nice functions on germs of continuous functions at a point
https://mathoverflow.net/questions/184768
-/
open Filter Topology
namespace OMA.S_mo_184768

def near (a : ℝ) : Setoid C(ℝ, ℝ) where
  r f g := (f : ℝ → ℝ) =ᶠ[𝓝 a] (g : ℝ → ℝ)
  iseqv := ⟨fun _ => Filter.EventuallyEq.rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev ContGerm (a : ℝ) := Quotient (near a)

def germ (a : ℝ) (f : C(ℝ, ℝ)) : ContGerm a := Quotient.mk (near a) f

/-- The derivative, extended by zero when absent, gives a real functional on the
whole germ space, not just a function of evaluation. -/
theorem main : ∀ a : ℝ, ∃ D : ContGerm a → ℝ,
    (∀ f : C(ℝ, ℝ), D (germ a f) = deriv (f : ℝ → ℝ) a) ∧
    ¬ ∃ E : ℝ → ℝ, ∀ f : C(ℝ, ℝ), D (germ a f) = E (f a) := by sorry
end OMA.S_mo_184768
