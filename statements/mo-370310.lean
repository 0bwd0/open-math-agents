import Mathlib

/-!
# Disjoint paths in temporal graphs
[Source](https://mathoverflow.net/questions/370310)

We prove that finding a pair of internally vertex-disjoint `s`-`t` paths in a
temporal graph such that at least one path is operational in every period
(even when no single path is operational across all periods, and at most two
edges fail per period) is NP-hard via an explicit linear-size many-one
reduction from 3-SAT.
-/

namespace OMA.S_mo_370310

/-- A path `p` is good at period `τ` if all its edges are operational at `τ`. -/
def GoodAt {V τ : Type*} {G : SimpleGraph V} {s t : V}
    (op : τ → Sym2 V → Prop) (i : τ) (p : G.Walk s t) : Prop :=
  ∀ e ∈ p.edges, op i e

/-- Two `s`-`t` walks are internally vertex-disjoint if they share only `s` and `t`. -/
def InternallyDisjoint {V : Type*} {G : SimpleGraph V} {s t : V}
    (p₁ p₂ : G.Walk s t) : Prop :=
  ∀ v, v ∈ p₁.support → v ∈ p₂.support → v = s ∨ v = t

/-- No single `s`-`t` path is operational across all periods. -/
def NoSingleGoodPath {V τ : Type*} (G : SimpleGraph V) (s t : V)
    (op : τ → Sym2 V → Prop) : Prop :=
  ¬ ∃ p : G.Walk s t, p.IsPath ∧ ∀ i : τ, GoodAt op i p

/-- There exist two internally vertex-disjoint `s`-`t` paths such that at least
one of them is good in every period. -/
def HasGoodPair {V τ : Type*} (G : SimpleGraph V) (s t : V)
    (op : τ → Sym2 V → Prop) : Prop :=
  ∃ p₁ p₂ : G.Walk s t,
    p₁.IsPath ∧ p₂.IsPath ∧ InternallyDisjoint p₁ p₂ ∧
    ∀ i : τ, GoodAt op i p₁ ∨ GoodAt op i p₂

/-- Satisfiability of a 3-CNF formula with `n` variables and `m` clauses. -/
def IsSat {n m : ℕ} (φ : Fin m → Fin 3 → Fin n × Bool) : Prop :=
  ∃ α : Fin n → Bool, ∀ j : Fin m, ∃ k : Fin 3, α (φ j k).1 = (φ j k).2

/-- Vertex set of the linear-size reduction graph (`3n + 4m + 4` vertices). -/
abbrev Vert (n m : ℕ) :=
  Unit ⊕ Unit ⊕ Fin (n + 1) ⊕ (Fin n × Bool) ⊕ Fin (m + 1) ⊕ (Fin m × Fin 3)

abbrev vSrc {n m : ℕ} : Vert n m := Sum.inl ()
abbrev vDst {n m : ℕ} : Vert n m := Sum.inr (Sum.inl ())
abbrev varHub {n m : ℕ} (i : Fin (n + 1)) : Vert n m := Sum.inr (Sum.inr (Sum.inl i))
abbrev varLit {n m : ℕ} (i : Fin n) (b : Bool) : Vert n m :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b))))
abbrev clsHub {n m : ℕ} (j : Fin (m + 1)) : Vert n m :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
abbrev clsLit {n m : ℕ} (j : Fin m) (k : Fin 3) : Vert n m :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, k)))))

/-- Directed adjacency relation underlying the reduction graph. -/
def dirEdge {n m : ℕ} : Vert n m → Vert n m → Prop
  | Sum.inl (), Sum.inr (Sum.inr (Sum.inl i)) => i = 0
  | Sum.inl (), Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => j = 0
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl ()) => i = Fin.last n
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))), Sum.inr (Sum.inl ()) => j = Fin.last m
  | Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, _)))) =>
      i = k.castSucc
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, _)))), Sum.inr (Sum.inr (Sum.inl i)) =>
      i = k.succ
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (l, _))))) =>
      j = l.castSucc
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (l, _))))),
      Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) =>
      j = l.succ
  | _, _ => False

/-- Undirected simple graph for the 3-SAT reduction. -/
def redGraph (n m : ℕ) : SimpleGraph (Vert n m) :=
  SimpleGraph.fromRel dirEdge

/-- Period set of the reduction (`3m + 2` periods). -/
abbrev Period (m : ℕ) := Unit ⊕ Unit ⊕ (Fin m × Fin 3)

/-- Edge operationality schedule for a 3-CNF formula `φ`. -/
def redOp {n m : ℕ} (φ : Fin m → Fin 3 → Fin n × Bool) :
    Period m → Sym2 (Vert n m) → Prop
  | Sum.inl (), e => e ≠ s(vSrc, varHub 0)
  | Sum.inr (Sum.inl ()), e => e ≠ s(vSrc, clsHub 0)
  | Sum.inr (Sum.inr (j, k)), e =>
      let lit := φ j k
      e ≠ s(varHub lit.1.castSucc, varLit lit.1 (!lit.2)) ∧
      e ≠ s(clsHub j.castSucc, clsLit j k)

theorem main :
    ∀ (n m : ℕ) (φ : Fin m → Fin 3 → Fin n × Bool),
      Fintype.card (Vert n m) = 3 * n + 4 * m + 4 ∧
      Fintype.card (Period m) = 3 * m + 2 ∧
      NoSingleGoodPath (redGraph n m) vSrc vDst (redOp φ) ∧
      (IsSat φ ↔ HasGoodPair (redGraph n m) vSrc vDst (redOp φ)) := by
  sorry

end OMA.S_mo_370310
