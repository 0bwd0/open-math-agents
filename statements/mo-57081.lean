import Mathlib
/-!
# The self-map is onto the centralizer
For the map w(v)=v²u₁v⁻¹ in the question, every target commuting with u₁
has the explicit preimage v=target·u₁⁻¹. The proof works in any group,
and hence in the unitary group of any Hilbert space.
Source: https://mathoverflow.net/questions/57081
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_57081

theorem main : ∀ {G : Type*} [Group G] (u target : G), Commute target u →
  ∃ v : G, Commute v u ∧ v^2*u*v⁻¹ = target := by sorry
end OMA.S_mo_57081