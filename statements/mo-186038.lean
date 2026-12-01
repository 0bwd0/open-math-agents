import Mathlib
/-! # Infinite Fubini rule for co/limits
https://mathoverflow.net/questions/186038

Counterexample to the claimed equivalence of existence. Use countably many discrete
two-object categories and a poset as target. A bifunctor on this discrete source is
just an object assignment `T`, and its end is the greatest lower bound of its
diagonal values. Partition the coordinates into the head and the infinite tail.
-/
namespace OMA.S_mo_186038

abbrev Seq := ℕ → Bool

def diag {D : Type} (T : Seq → Seq → D) (b : Bool) (s : Seq) : D :=
  T (fun n => Nat.casesOn n b s) (fun n => Nat.casesOn n b s)

theorem main : ∃ (D : Type) (_ : PartialOrder D) (T : Seq → Seq → D) (e : D),
    IsGLB (Set.range (fun s => T s s)) e ∧
    (∃ g : Bool → D, (∀ b, IsGLB (Set.range (diag T b)) (g b)) ∧
      IsGLB (Set.range g) e) ∧
    ¬ (∃ (h : Seq → D) (v : D),
      (∀ s, IsGLB (Set.range (fun b => diag T b s)) (h s)) ∧ IsGLB (Set.range h) v) := by sorry
end OMA.S_mo_186038
