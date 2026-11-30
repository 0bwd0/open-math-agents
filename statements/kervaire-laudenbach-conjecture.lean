import Mathlib

/-!
# Kervaire–Laudenbach conjecture

Source: M. A. Kervaire, *On higher dimensional knots*, in Differential and Combinatorial
Topology (Princeton, 1965), 105–119, and F. Laudenbach, *Topologie de la dimension trois:
homotopie et isotopie*, Astérisque 12 (1974). Status: L. Chen, *The Kervaire conjecture and the
minimal complexity of surfaces*, Trans. Amer. Math. Soc. 379 (2026), 587–626 (arXiv:2302.09811),
which describes the conjecture as open in general. Known cases: finite groups (Gerstenhaber and
Rothaus, 1962), torsion-free groups (Klyachko, 1993), and Connes-embeddable groups (Pestov, 2008),
in particular all sofic groups.

Statement: if `G` is a nontrivial group, then adding one generator and one relator to `G`
never gives the trivial group, i.e. for every `w ∈ G ∗ ℤ` the quotient of the free product
`G ∗ ℤ` by the normal closure of `w` is nontrivial. Equivalently, `G ∗ ℤ` is not the normal
closure of a single element.

Modelling choices:
* The free product `G ∗ ℤ` is `Monoid.Coprod G (Multiplicative ℤ)` (Mathlib's coproduct of
  groups), and the relator `w` is killed by quotienting by `Subgroup.normalClosure {w}`.
* `G` ranges over groups in `Type`. Nothing is lost: triviality of the quotient is witnessed
  by countably many finite expressions, so a closure (Löwenheim–Skolem) argument turns a
  counterexample in any universe into a countable one.
-/

namespace OMA.S_kervaire_laudenbach_conjecture

/-- Kervaire–Laudenbach: for a nontrivial group `G` and any `w ∈ G ∗ ℤ`, the group
`(G ∗ ℤ) / ⟨⟨w⟩⟩` is nontrivial. -/
theorem main : ∀ (G : Type) [Group G], Nontrivial G →
    ∀ w : Monoid.Coprod G (Multiplicative ℤ),
      Nontrivial (Monoid.Coprod G (Multiplicative ℤ) ⧸ Subgroup.normalClosure {w}) := by
  sorry

end OMA.S_kervaire_laudenbach_conjecture
