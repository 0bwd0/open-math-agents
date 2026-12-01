import Mathlib
/-! # Can we find a holomorphic representative in an equivalence class?
https://mathoverflow.net/questions/406553 -/
namespace OMA.S_mo_406553
abbrev X := ℂ × ℂ
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
/-- Arbitrary choices of SL lifts of the projective values on U. -/
def Valid (U : Set X) (f : X → M) := ∀ x ∈ U, (f x).det = 1
/-- Equality of column Gram matrices is equivalence modulo left SU(2), independent of lift signs. -/
def Related (U : Set X) (f g : X → M) := ∀ x ∈ U, (f x).conjTranspose * f x = (g x).conjTranspose * g x
/-- Holomorphicity in PSL means existence of local holomorphic SL lifts, up to sign. -/
def HolAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → M) (x : E) :=
  ∃ F : E → M, (∀ᶠ y in nhds x, f y = F y ∨ f y = -F y) ∧ ∀ i j, DifferentiableAt ℂ (fun y => F y i j) x
theorem main : ∀ (U : Set X), IsOpen U → ∀ g : X → M, Valid U g →
  (∃ a : X → M, Valid U a ∧ Related U a g ∧ ∀ x ∈ U, HolAt (fun z => a (z,x.2)) x.1) →
  (∃ b : X → M, Valid U b ∧ Related U b g ∧ ∀ x ∈ U, HolAt (fun z => b (x.1,z)) x.2) →
  ∃ h : X → M, Valid U h ∧ Related U h g ∧ ∀ x ∈ U, HolAt h x := by sorry
end OMA.S_mo_406553
