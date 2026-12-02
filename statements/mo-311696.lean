import Mathlib

/-!
# Finite groups with an infinite ω-th automorphism tower stage

Source: https://mathoverflow.net/questions/311696

The automorphism tower of a group `G` is `G₀ = G`, `Gₙ₊₁ = Aut(Gₙ)`, where the map `Gₙ → Gₙ₊₁`
sends `g` to the inner automorphism `x ↦ g * x * g⁻¹`, and `G_ω` is the direct limit of
`G₀ → G₁ → G₂ → ⋯`. These maps need not be injective: their kernels are the centers. By Wielandt's
theorem the tower of a finite centerless group terminates after finitely many steps. Hamkins left
four open questions in his paper Every group has a terminating transfinite automorphism tower
(Proc. Amer. Math. Soc. 126 (1998)), and the question asks whether there has been progress on them.
Formalized here: the last of the four, whether there is a finite group `G` such that `G_ω` is
infinite. `main` states the answer yes. A disproof shows that `G_ω` is finite for every finite
group `G`.

Formalization: `tower G n` is the bundled group `Gₙ`, `step G n` is the conjugation map
`Gₙ → Gₙ₊₁` (`MulAut.conj`), and `lift G n k` is the composite map `Gₙ → Gₙ₊ₖ`. Two elements of
`Gₙ` have the same image in the direct limit `G_ω` exactly when they become equal at some later
stage, and `G_ω` is the increasing union of the images of the `Gₙ`. So `G_ω` is infinite exactly
when, for every `N`, some `Gₙ` contains `N` elements whose images stay pairwise distinct at every
later stage; this is `OmegaInfinite G`. The groups range over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_311696

def tower (G : Type) [Group G] : ℕ → GrpCat.{0}
  | 0 => GrpCat.of G
  | n + 1 => GrpCat.of (MulAut (tower G n))

def step (G : Type) [Group G] (n : ℕ) : tower G n → tower G (n + 1) :=
  fun g => MulAut.conj g

def lift (G : Type) [Group G] (n : ℕ) : (k : ℕ) → tower G n → tower G (n + k)
  | 0 => id
  | k + 1 => step G (n + k) ∘ lift G n k

def OmegaInfinite (G : Type) [Group G] : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, ∃ s : Finset (tower G n), s.card = N ∧
    ∀ k : ℕ, Set.InjOn (lift G n k) (s : Set (tower G n))

theorem main : ∃ (G : Type) (_ : Group G), Finite G ∧ OmegaInfinite G := by
  sorry

end OMA.S_mo_311696
