import Mathlib

/-! # Algebraic structure of integral Steenrod squares
https://mathoverflow.net/questions/226832

Work on total cohomology, forgetting the grading. The hypotheses are the ordinary
mod-two Adem law, exponent two, Bockstein exactness, and the standard identity
for reduction of an odd integral square. -/
namespace OMA.S_mo_226832

variable {I M : Type*} [AddCommGroup I] [AddCommGroup M]

def intSq (β : M →+ I) (ρ : I →+ M) (S : ℕ → M →+ M) (n : ℕ) (x : I) : I :=
  β (S (n-1) (ρ x))

def coeff (a b c : ℕ) := (b-c-1).choose (a-2*c)

theorem main : ∀ (I M : Type*) [AddCommGroup I] [AddCommGroup M]
    (β : M →+ I) (ρ : I →+ M) (S : ℕ → M →+ M),
    (∀ y : M, 2 • y = 0) → (∀ x : I, β (ρ x) = 0) →
    (∀ n, Odd n → ∀ y, ρ (β (S (n-1) y)) = S n y) →
    (∀ a b, a < 2*b → ∀ y, S a (S b y) =
      ∑ c ∈ Finset.range (a/2+1), coeff a b c • S (a+b-c) (S c y)) →
    ∀ a b, Odd a → Odd b → a < 2*b → ∀ x,
      intSq β ρ S a (intSq β ρ S b x) =
        ∑ c ∈ (Finset.range (a/2+1)).filter (fun c => Odd c),
          coeff a b c • intSq β ρ S (a+b-c) (intSq β ρ S c x) := by sorry

end OMA.S_mo_226832
