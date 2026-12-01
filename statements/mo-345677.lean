import Mathlib
/-! # Quasi-isomorphism and homotopy equivalence between diagrams of chain complexes
https://mathoverflow.net/questions/345677

Diagrams are specified on objects and generating arrows (naturality on generators suffices).
A finite exhaustive filtration is presented by successive degreewise short exact sequences.
-/
namespace OMA.S_mo_345677
variable (k : Type) [Field k] (I : Type) (E : I → I → Type)
structure Dgm where
  V : I → ℤ → ModuleCat.{0} k
  d : ∀ i n, V i (n+1) →ₗ[k] V i n
  sq : ∀ i n x, d i n (d i (n+1) x) = 0
  a : ∀ {i j}, E i j → ∀ n, V i n →ₗ[k] V j n
  comm : ∀ {i j} (e : E i j) n x, a e n (d i n x) = d j n (a e (n+1) x)
variable {k I E}
structure Map (C D : Dgm k I E) where
  f : ∀ i n, C.V i n →ₗ[k] D.V i n
  dcomm : ∀ i n x, f i n (C.d i n x) = D.d i n (f i (n+1) x)
  nat : ∀ {i j} (e : E i j) n x, f j n (C.a e n x) = D.a e n (f i n x)
structure HInvSide {C D : Dgm k I E} (f : Map C D) (g : Map D C) where
  h : ∀ i n, C.V i n →ₗ[k] C.V i (n+1)
  nat : ∀ {i j} (e : E i j) n x, h j n (C.a e n x) = C.a e (n+1) (h i n x)
  eqn : ∀ i n x, g.f i (n+1) (f.f i (n+1) x) - x = C.d i (n+1) (h i (n+1) x) + h i n (C.d i n x)
def HE {C D : Dgm k I E} (f : Map C D) := ∃ g : Map D C, Nonempty (HInvSide f g) ∧ Nonempty (HInvSide g f)
structure Layer (A B Q : Dgm k I E) where
  inc : Map A B
  proj : Map B Q
  inj : ∀ i n, Function.Injective (inc.f i n)
  exactness : ∀ i n, LinearMap.range (inc.f i n) = LinearMap.ker (proj.f i n)
  surj : ∀ i n, Function.Surjective (proj.f i n)
/-- Build a filtered map, requiring a natural homotopy equivalence on each graded piece. The one-layer filtration has graded map the map itself. -/
inductive Filtered : ∀ {C D : Dgm k I E}, Map C D → Prop where
  | base {C D} (f : Map C D) (gr : HE f) : Filtered f
  | step {A B Q A' B' Q' : Dgm k I E} {u : Map A A'} (f : Map B B') (v : Map Q Q') (L : Layer A B Q) (R : Layer A' B' Q') (prev : Filtered u) (gr : HE v) (lo : ∀ i n x, f.f i n (L.inc.f i n x) = R.inc.f i n (u.f i n x)) (hi : ∀ i n x, v.f i n (L.proj.f i n x) = R.proj.f i n (f.f i n x)) : Filtered f

theorem main : ∀ (k : Type) [Field k] (I : Type) (E : I → I → Type) (C D : Dgm k I E) (f : Map C D), Filtered f → HE f := by sorry
end OMA.S_mo_345677
