import Mathlib
/-! # Max flow with minimum number of edges
https://mathoverflow.net/questions/409117

A finite network is represented by directed edge endpoint maps.  The theorem gives
an exact finite-support-enumeration algorithm: enumerate all zero/nonzero edge
patterns, run any correct maximum-flow routine on the capacities restricted to
that pattern, and retain the lexicographically best value/support-size result.
-/
namespace OMA.S_mo_409117
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m : ℕ}
abbrev Flow (K : Type) (m : ℕ) := Fin m → K
def net (a b : Fin m → Fin n) (f : Flow K m) (v : Fin n) : K :=
  (∑ e, if a e = v then f e else 0) - ∑ e, if b e = v then f e else 0
def feasible (a b : Fin m → Fin n) (s t : Fin n) (c f : Flow K m) : Prop :=
  (∀ e, 0 ≤ f e ∧ f e ≤ c e) ∧ ∀ v, v ≠ s → v ≠ t → net a b f v = 0
def support (f : Flow K m) := Finset.univ.filter (fun e => 0 < f e)
def masks : (k : ℕ) → List (Fin k → Bool)
  | 0 => [fun _ => false]
  | k+1 => (masks k).flatMap fun p => [Fin.cons false p, Fin.cons true p]
def restrictCap (c : Flow K m) (p : Fin m → Bool) : Flow K m := fun e => if p e then c e else 0
def atLeast (v : Flow K m → K) (f g : Flow K m) : Prop :=
  v g ≤ v f ∧ (v f = v g → (support f).card ≤ (support g).card)
def best (v : Flow K m → K) (f : Flow K m) : List (Flow K m) → Flow K m
  | [] => f
  | g :: gs => best v (if v f < v g ∨ (v f = v g ∧ (support g).card ≤ (support f).card) then g else f) gs
def solve (a b : Fin m → Fin n) (s : Fin n) (c : Flow K m) (mf : Flow K m → Flow K m) :=
  best (fun f => net a b f s) (mf c) ((masks m).map fun p => mf (restrictCap c p))
theorem main : ∀ {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m : ℕ}
    (a b : Fin m → Fin n) (s t : Fin n) (hst : s ≠ t) (c : Flow K m) (hc : ∀ e, 0 ≤ c e)
    (mf : Flow K m → Flow K m),
    (hm : ∀ d, (∀ e, 0 ≤ d e) → feasible a b s t d (mf d) ∧ ∀ g, feasible a b s t d g → net a b g s ≤ net a b (mf d) s) →
    feasible a b s t c (solve a b s c mf) ∧ ∀ g, feasible a b s t c g → atLeast (fun f => net a b f s) (solve a b s c mf) g := by sorry
end OMA.S_mo_409117
