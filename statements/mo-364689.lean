import Mathlib
/-! # Characters, centralizers and cosets
https://mathoverflow.net/questions/364689 -/
namespace OMA.S_mo_364689
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]
def weight (x y : G) : ℕ :=
  (Finset.univ.filter (fun a : G => a*x = x*a ∧ (a*y⁻¹)*(x*y) = (x*y)*(a*y⁻¹))).card
def orb (x y : G) : Finset G :=
  (Finset.univ.filter (fun a : G => a*x = x*a)).image (fun a => a*y*a⁻¹)
theorem main : ∀ (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (x : G) (R : Finset G),
    (∀ y : G, ∃! r : G, r ∈ R ∧ y ∈ orb x r) →
    (∑ y : G, (weight x y : ℂ) * ρ.character (y*x*y⁻¹*x⁻¹)) =
      ((Finset.univ.filter (fun a : G => a*x = x*a)).card : ℂ) *
        ∑ r ∈ R with r⁻¹*(x*r)*r ∈ orb x (x*r), ρ.character (r*x*r⁻¹*x⁻¹) := by sorry
end OMA.S_mo_364689
