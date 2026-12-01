import Mathlib
/-! # Distance-preserving graph contraction to a given set of vertices
https://mathoverflow.net/questions/309299 -/
namespace OMA.S_mo_309299
open scoped ENNReal
/-- Infinity denotes a missing edge; the matrix stores the lightest parallel edge. -/
abbrev Weight (V : Type) := V → V → ℝ≥0∞
def cost {V : Type} (w : Weight V) (a : V) : List V → V → ℝ≥0∞
  | [], b => w a b
  | k :: l, b => w a k + cost w k l b
noncomputable def distance {V : Type} (w : Weight V) (a b : V) : ℝ≥0∞ :=
  ⨅ l : List V, cost w a l b
noncomputable def bypass {V : Type} (w : Weight V) (k : V) : Weight V :=
  fun a b => min (w a b) (w a k + w k b)
noncomputable def eliminate {V : Type} (w : Weight V) : List V → Weight V
  | [] => w
  | k :: l => eliminate (bypass w k) l
/-- Eliminate the complement in any order, then restrict to exactly the terminals. -/
theorem main : ∀ (V : Type) [Fintype V] (w : Weight V)
    (hs : ∀ a b, w a b = w b a) (hz : ∀ a, w a a = 0)
    (S : Finset V) (removed : List V) (hn : removed.Nodup)
    (hc : ∀ v, v ∈ removed ↔ v ∉ S), ∀ a b : S,
    distance (fun i j : S => eliminate w removed i.val j.val) a b = distance w a.val b.val := by sorry
end OMA.S_mo_309299
