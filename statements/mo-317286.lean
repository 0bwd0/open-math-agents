import Mathlib
/-! # Nonabelian finite groups with locally commuting presentation
https://mathoverflow.net/questions/317286

A context specifies finitely many mutually commuting letters (a map from a
finite type) and relator words on those letters. Its implicit relators include
both orientations of every pairwise commutator. We use the universal mapping
property of the presentation, with generation stated explicitly.
-/
namespace OMA.S_mo_317286
structure Context (S : Type) where
  n : ℕ
  letter : Fin n → S
  words : List (List (Fin n × Bool))

def Context.Holds {S H : Type} [Group H] (c : Context S) (f : S → H) : Prop :=
  (∀ i j, Commute (f (c.letter i)) (f (c.letter j))) ∧
  ∀ w ∈ c.words, (w.map (fun p => if p.2 then f (c.letter p.1) else (f (c.letter p.1))⁻¹)).prod = 1

def SolutionGroup (G : Type) [Group G] : Prop :=
  ∃ (S : Type) (_ : Finite S) (C : List (Context S)) (g : S → G),
    Subgroup.closure (Set.range g) = ⊤ ∧ (∀ c ∈ C, c.Holds g) ∧
    ∀ (H : Type) [Group H] (f : S → H), (∀ c ∈ C, c.Holds f) →
      ∃ φ : G →* H, ∀ i, φ (g i) = f i

/-- From any known finite nonabelian example one obtains an example of order
not even a power of two (hence not any of the indicated Pauli groups). -/
theorem main : ∀ (G : Type) [Group G] [Finite G], SolutionGroup G →
    (∃ x y : G, x*y ≠ y*x) →
    ∃ (K : Type) (_ : Group K) (_ : Finite K), SolutionGroup K ∧
      (∃ x y : K, x*y ≠ y*x) ∧ (∀ n : ℕ, Nat.card K ≠ 2^n) := by sorry
end OMA.S_mo_317286
