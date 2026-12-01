import Mathlib
/-! # Adjoint functor for thickening covers in metric spaces
https://mathoverflow.net/questions/503425

An adjoint requires, first, a functor over the underlying maps. `Lift` spells out exactly the arrow data and laws for such a functor with the prescribed object action. -/
namespace OMA.S_mo_503425
structure Pair where
  E : Type
  metric : MetricSpace E
  X : Set E
instance (P : Pair) : MetricSpace P.E := P.metric
structure Map (P Q : Pair) where
  f : P.E → Q.E
  lip : LipschitzWith 1 f
  maps : Set.MapsTo f P.X Q.X
def Map.comp {P Q T : Pair} (g : Map Q T) (f : Map P Q) : Map P T :=
  ⟨g.f ∘ f.f, by simpa using g.lip.comp f.lip, g.maps.comp f.maps⟩
def Map.id (P : Pair) : Map P P := ⟨fun x => x, LipschitzWith.id, fun _ h => h⟩
def Balls (e : ℝ) (P : Pair) := {U : Set P.E // ∃ x ∈ P.X, U = Metric.ball x e}
structure Lift (e : ℝ) where
  act : ∀ {P Q : Pair}, Map P Q → Balls e P → Balls e Q
  incl : ∀ {P Q : Pair} (f : Map P Q) (U : Balls e P), Set.MapsTo f.f U.val (act f U).val
  ident : ∀ (P : Pair) (U : Balls e P), act (Map.id P) U = U
  comp : ∀ {P Q T : Pair} (g : Map Q T) (f : Map P Q) (U : Balls e P), act (g.comp f) U = act g (act f U)
theorem main : ∃ e : ℝ, 0 < e ∧ Nonempty (Lift e) := by sorry
end OMA.S_mo_503425
