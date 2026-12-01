import Mathlib

/-!
# Exact counting with convex constraints in fixed dimension

MathOverflow question by VS., CC BY-SA 4.0.
Source: https://mathoverflow.net/questions/368509
License: https://creativecommons.org/licenses/by-sa/4.0/
Credit: @thomasharvey94

The question does not specify how general convex constraints are encoded.
For succinct polygons with an exact polynomial-time separation oracle we give
a reduction from counting satisfying assignments, already in dimension two.
The inequalities indexed by i are generated implicitly by a Boolean formula.
The local membership criterion below needs only the two consecutive heights.
For explicit quadratic semialgebraic constraints there is also a classical
factoring reduction of Khachiyan and Porkolab (2000), p. 210.
-/

namespace OMA.S_mo_368509
open Finset

inductive Formula (k : ℕ) where
  | var (i : Fin k)
  | neg (f : Formula k)
  | conj (f g : Formula k)
  | disj (f g : Formula k)

def Formula.eval {k : ℕ} (z : Fin k → Bool) : Formula k → Bool
  | .var i => z i
  | .neg f => !(f.eval z)
  | .conj f g => f.eval z && g.eval z
  | .disj f g => f.eval z || g.eval z

def bits (k t : ℕ) (i : Fin k) : Bool := t.testBit i
def tag {k : ℕ} (f : Formula k) (t : ℕ) : Bool :=
  if t < 2^k then f.eval (bits k t) else false

def height (b : ℕ → Bool) (i : ℕ) : ℤ := (i:ℤ)^2 + (b i).toNat
def slope (b : ℕ → Bool) (i : ℕ) := height b (i+1)-height b i
def line (b : ℕ → Bool) (i : ℕ) (x : ℝ) : ℝ :=
  height b i + (slope b i:ℝ)*(x-i)

def body (N : ℕ) (b : ℕ → Bool) : Set (ℝ × ℝ) := {q |
  0 ≤ q.1 ∧ q.1 ≤ N ∧ 0 ≤ q.2 ∧ q.2 ≤ (N:ℝ)^2+1 ∧ ∀ j<N, line b j q.1 ≤ q.2}

noncomputable def points (N : ℕ) (b : ℕ → Bool) : Finset (ℕ × ℕ) := by
  classical
  exact ((range (N+1)) ×ˢ (range (N^2+2))).filter fun q =>
    ((q.1:ℝ),(q.2:ℝ)) ∈ body N b

def satCount {k : ℕ} (f : Formula k) := (univ.filter (fun z => f.eval z)).card

theorem main :
    (∀ N b, Convex ℝ (body N b)) ∧
    (∀ (N : ℕ) (b : ℕ → Bool) (q : ℝ × ℝ) (i : ℕ), i < N → (i:ℝ) ≤ q.1 → q.1 ≤ i+1 →
      (q ∈ body N b ↔ 0 ≤ q.2 ∧ q.2 ≤ (N:ℝ)^2+1 ∧ line b i q.1 ≤ q.2)) ∧
    (∀ N b (q : ℤ × ℤ), ((q.1:ℝ),(q.2:ℝ)) ∈ body N b ↔
      ∃ a ∈ points N b, (a.1:ℤ)=q.1 ∧ (a.2:ℤ)=q.2) ∧
    (∀ N : ℕ, 0 < N → 6*(points N (fun _ => false)).card + N*(N+1)*(2*N+1) =
      6*(N+1)*(N^2+2)) ∧
    (∀ {k : ℕ} (f : Formula k),
      (points (2^k) (tag f)).card + satCount f = (points (2^k) (fun _ => false)).card) := by
  sorry

end OMA.S_mo_368509
