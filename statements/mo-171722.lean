import Mathlib
/-! # Orbit-Stabilizer theorem for continuous groups
https://mathoverflow.net/questions/171722
-/
namespace OMA.S_mo_171722

def orbitMap {M V : Type*} [SMul M V] (v : V) (m : M) : MulAction.orbit M v :=
  ⟨m • v, m, rfl⟩

/-- Orbit equivalence on the acting semigroup, at the given vector. -/
def orbitRel {M V : Type*} [SMul M V] (v : V) : Setoid M :=
  Setoid.ker (fun m : M => m • v)

theorem main :
    (∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (x : X),
      ∃ e : (G ⧸ MulAction.stabilizer G x) ≃ MulAction.orbit G x,
        (∀ g : G, e (QuotientGroup.mk g) = orbitMap x g) ∧ Continuous e ∧
        (Continuous e.symm ↔ Topology.IsQuotientMap (orbitMap (M := G) x)) ∧
        (CompactSpace G → T2Space X → Continuous e.symm)) ∧
    (∀ (M K V : Type*) [Semigroup M] [Field K] [AddCommGroup V] [Module K V]
      [SemigroupAction M V] (v : V),
      (∀ a b c : M, (orbitRel v).r a b → (orbitRel v).r (c * a) (c * b)) ∧
      ∃ e : Quotient (orbitRel (M := M) v) ≃ MulAction.orbit M v,
        ∀ m : M, (e (Quotient.mk _ m) : V) = m • v) := by sorry
end OMA.S_mo_171722
