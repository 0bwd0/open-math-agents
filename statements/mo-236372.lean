import Mathlib
/-! # A finite supersolvable group with generators of prescribed order
https://mathoverflow.net/questions/236372 -/
namespace OMA.S_mo_236372

/-- Quotient characterization of finite supersolvability: each nontrivial quotient contains a nontrivial cyclic normal subgroup. -/
def Supersolvable (G : Type*) [Group G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
    ∃ C : Subgroup (G ⧸ N), C.Normal ∧ C ≠ ⊥ ∧ IsCyclic C

/-- All maximal normal subgroups have index two. -/
theorem main : ∀ (G : Type*) [Group G] [Finite G], Supersolvable G →
    ∀ (a b : G) (k : ℕ), 1 < k → orderOf a = 2 → orderOf b = 2 ^ k →
    Subgroup.closure ({a, b} : Set G) = ⊤ →
    ∀ (N : Subgroup G) [N.Normal], N ≠ ⊤ →
    (∀ H : Subgroup G, H.Normal → N ≤ H → H = N ∨ H = ⊤) → N.index = 2 := by sorry
end OMA.S_mo_236372
