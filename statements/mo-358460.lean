import Mathlib

/-! # How related are Fourier transforms on finite groups and Fourier transforms on graphs?
https://mathoverflow.net/questions/358460

On an undirected Cayley graph the representation block of the adjacency operator is
Hermitian. Choosing a spectral basis in that block makes matrix coefficients of the
representation Laplacian modes. The corresponding signal pairings are the entries
of the group Fourier transform in those column coordinates. -/
namespace OMA.S_mo_358460
open Matrix

noncomputable def lap {G : Type*} [Group G] (S : Finset G) (f : G → ℂ) (x : G) : ℂ :=
  (S.card : ℂ) * f x - ∑ s ∈ S, f (x * s)

noncomputable def fourier {G n : Type*} [Fintype G] (ρ : G → Matrix n n ℂ) (f : G → ℂ) : Matrix n n ℂ :=
  ∑ g, f g • ρ g

theorem main : ∀ (G n : Type*) [Group G] [Fintype G] [Fintype n] [DecidableEq n]
    (S : Finset G), 1 ∉ S → (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ (ρ : G →* Matrix n n ℂ), (∀ g, (ρ g).conjTranspose = ρ g⁻¹) →
    ∃ (b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n)) (freq : n → ℝ),
      (∀ j i x, lap S (fun g => (ρ g).mulVec (b j).ofLp i) x =
        (freq j : ℂ) * (ρ x).mulVec (b j).ofLp i) ∧
      (∀ (f : G → ℂ) j i, (fourier ρ f).mulVec (b j).ofLp i =
        ∑ g, f g * (ρ g).mulVec (b j).ofLp i) := by sorry
end OMA.S_mo_358460
