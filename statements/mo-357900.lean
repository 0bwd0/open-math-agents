import Mathlib

/-!
# Is there a method to find the order of a lift of an element of order 2 to the Schur cover?
Source: https://mathoverflow.net/questions/357900

Use coordinates in the covering kernel M: fix one representative t of the
involution, with square c in M. For another lift y its coordinate is d=y/t.
The same c can be used for the entire fibre. Search for the first annihilating
power of d²c using just the finite multiplication table of M. This applies to
every central cover, hence in particular to the Schur cover.
-/
namespace OMA.S_mo_357900

def fibreOrder {M : Type} [Group M] [Fintype M] [DecidableEq M] (c d : M) : ℕ :=
  let S := (Finset.Icc 1 (Fintype.card M)).filter (fun n => (d ^ 2 * c) ^ n = 1)
  if h : S.Nonempty then 2 * S.min' h else 0

theorem main : ∀ (E G : Type) [Group E] [Group G] [Finite E] [Finite G]
    (π : E →* G) (hs : Function.Surjective π) (hc : π.ker ≤ Subgroup.center E)
    (hsimple : IsSimpleGroup G) (hn : ∃ a b : G, a * b ≠ b * a)
    [Fintype π.ker] [DecidableEq π.ker] (g : G) (hg : orderOf g = 2)
    (t : E) (ht : π t = g),
    ∃ hc2 : t ^ 2 ∈ π.ker, ∀ (y : E) (hy : π y = g),
      ∃ hd : y * t⁻¹ ∈ π.ker, orderOf y = fibreOrder (M := π.ker) ⟨t ^ 2, hc2⟩ ⟨y * t⁻¹, hd⟩ := by
  sorry

end OMA.S_mo_357900
