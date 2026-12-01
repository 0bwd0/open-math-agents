import Mathlib
/-! # Extensions of Z/p by Z/p and uniqueness of cokernels
https://mathoverflow.net/questions/92986 -/
namespace OMA.S_mo_92986
variable (p : ℕ) [Fact p.Prime]
def inc : ZMod p →+ ZMod (p*p) := ZMod.lift p ⟨zmultiplesHom _ (p : ZMod (p*p)), by simp [← Nat.cast_mul]⟩
def red : ZMod (p*p) →+* ZMod p := ZMod.castHom (dvd_mul_right p p) _
def proj (i : (ZMod p)ˣ) : ZMod (p*p) →+ ZMod p := (AddMonoidHom.mulLeft (i : ZMod p)).comp (red p).toAddMonoidHom
/-- The projections are cokernels, uniquely isomorphic on the right, but their
extensions with fixed endpoints are equivalent only for equal labels. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], Function.Injective (inc p) ∧ ∀ (i : (ZMod p)ˣ), Function.Surjective (proj p i) ∧ (proj p i).ker = (inc p).range ∧ (∀ (A : Type) [AddCommGroup A] (f : ZMod (p*p) →+ A), f.comp (inc p) = 0 → ∃! g : ZMod p →+ A, g.comp (proj p i) = f) ∧ ∀ j : (ZMod p)ˣ, (∃! e : ZMod p ≃+ ZMod p, e.toAddMonoidHom.comp (proj p i) = proj p j) ∧ ((∃ e : ZMod (p*p) ≃+ ZMod (p*p), e.toAddMonoidHom.comp (inc p) = inc p ∧ (proj p j).comp e.toAddMonoidHom = proj p i) ↔ i = j) := by sorry
end OMA.S_mo_92986
