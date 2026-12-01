import Mathlib
/-! # How to construct a lattice having a subset of a given relations?
https://mathoverflow.net/questions/364816

A finite lattice structure is represented by its reflexive, antisymmetric and transitive order relation.
The search enumerates all relation tables on the given finite labeled set, keeps those satisfying the supplied
quadruple constraint, and removes isomorphic duplicates.
-/
namespace OMA.S_mo_364816
abbrev V (n : ℕ) := Fin n
abbrev Table (n : ℕ) := Finset (V n × V n)
abbrev Rules (n : ℕ) := Finset (V n × V n × V n × V n)
abbrev L {n} (t : Table n) (a b : V n) := (a,b) ∈ t
abbrev JoinAt {n} (t : Table n) (a b c : V n) := L t a c ∧ L t b c ∧ ∀ x, L t a x → L t b x → L t c x
abbrev MeetAt {n} (t : Table n) (a b d : V n) := L t d a ∧ L t d b ∧ ∀ x, L t x a → L t x b → L t x d
abbrev Good {n} (r : Rules n) (t : Table n) := (∀ a, L t a a) ∧ (∀ a b, L t a b → L t b a → a = b) ∧ (∀ a b c, L t a b → L t b c → L t a c) ∧ ∀ a b, ∃ c d, JoinAt t a b c ∧ MeetAt t a b d ∧ (¬ L t a b → ¬ L t b a → (a,b,c,d) ∈ r)
abbrev Iso {n} (s t : Table n) := ∃ p : Equiv.Perm (V n), ∀ a b, L s a b ↔ L t (p a) (p b)
noncomputable def prune {n} : List (Table n) → List (Table n)
| [] => []
| x :: xs => let ys := prune xs; if ys.any (fun y => decide (Iso x y)) then ys else x :: ys
noncomputable def search (n) (r : Rules n) : List (Table n) := by
  classical
  exact
    let vs := List.finRange n
    let pairs := vs.flatMap fun a => vs.map fun b => (a,b)
    prune ((pairs.sublists.map List.toFinset).filter fun t => decide (Good r t))

theorem main : ∀ n (r : Rules n), (∀ t ∈ search n r, Good r t) ∧ (∀ t, Good r t → ∃ s ∈ search n r, Iso t s) ∧ (search n r).Pairwise (fun s t => ¬ Iso s t) := by sorry
end OMA.S_mo_364816
