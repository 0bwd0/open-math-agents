import Mathlib

/-!
# Metric on line bundle defined fiberwise
[Source](https://mathoverflow.net/questions/448862)

On a complex locally ringed space `(X, O_X)` with residue fields identified with `ℂ`,
a continuous metric on a line bundle `L` (a locally free `O_X`-module of rank `1`)
satisfies compatibility with restriction, homogeneity `‖f • s‖ = |f| · ‖s‖`, and
non-vanishing on local frames. For every point `x : X`, this metric uniquely descends
from the stalk `L_x` to a well-defined norm on the complex fiber `ℂ ⊗_{O_{X,x}} L_x`.
-/

namespace OMA.S_mo_448862

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

/-- A section `e ∈ L(U)` is a local frame on `U` if for every open `V ⊆ U`,
multiplication by `e|_V` is a bijection `O_X(V) → L(V)`. -/
def IsLocalFrame (X : LocallyRingedSpace.{0})
    (L : PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat))
    (U : Opens X) (e : L.obj (op U)) : Prop :=
  ∀ (V : Opens X) (hVU : V ≤ U),
    Function.Bijective (fun f : X.presheaf.obj (op V) => f • L.map (homOfLE hVU).op e)

/-- A presheaf of `O_X`-modules is a line bundle if every point admits a local frame. -/
def IsLineBundle (X : LocallyRingedSpace.{0})
    (L : PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) : Prop :=
  ∀ x : X, ∃ (U : Opens X) (_ : x ∈ U) (e : L.obj (op U)), IsLocalFrame X L U e

/-- A continuous metric on a line bundle `L` over `(X, O_X)` with residue fields
identified with `ℂ`. -/
structure LineBundleMetric (X : LocallyRingedSpace.{0})
    (resEquiv : ∀ x : X, X.residueField x ≃+* ℂ)
    (L : PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)) where
  /-- Pointwise norm `‖s‖_U : U → ℝ` of a section `s ∈ L(U)`. -/
  norm : ∀ (U : Opens X), L.obj (op U) → U → ℝ
  /-- The metric takes nonnegative values. -/
  nonneg : ∀ (U : Opens X) (s : L.obj (op U)) (x : U), 0 ≤ norm U s x
  /-- Each function `‖s‖_U` is continuous on `U`. -/
  continuous : ∀ (U : Opens X) (s : L.obj (op U)), Continuous (norm U s)
  /-- (1) Compatibility with restriction to open subsets. -/
  res : ∀ {U V : Opens X} (hVU : V ≤ U) (s : L.obj (op U)) (x : V),
    norm V (L.map (homOfLE hVU).op s) x = norm U s ⟨x.1, hVU x.2⟩
  /-- (2) Homogeneity `‖f • s‖ = |f| · ‖s‖` with respect to evaluation in `ℂ`. -/
  smul : ∀ (U : Opens X) (f : X.presheaf.obj (op U)) (s : L.obj (op U)) (x : U),
    norm U (f • s) x = ‖resEquiv x.1 (X.evaluation x f)‖ * norm U s x
  /-- (3) Local frames have non-vanishing norm everywhere on their domain. -/
  ne_zero_of_localFrame : ∀ (U : Opens X) (e : L.obj (op U)),
    IsLocalFrame X L U e → ∀ x : U, norm U e x ≠ 0

theorem main :
    ∀ (X : LocallyRingedSpace.{0})
      (resEquiv : ∀ x : X, X.residueField x ≃+* ℂ)
      (L : PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)),
      IsLineBundle X L →
      ∀ (m : LineBundleMetric X resEquiv L) (x : X),
        letI : Algebra (X.presheaf.stalk x) ℂ :=
          RingHom.toAlgebra ((resEquiv x).toRingHom.comp (X.residue x).hom)
        ∃! ν : (ℂ ⊗[X.presheaf.stalk x]
            (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) L.presheaf x)) → ℝ,
          (∀ (U : Opens X) (hx : x ∈ U) (s : L.obj (op U)),
            ν ((1 : ℂ) ⊗ₜ[X.presheaf.stalk x]
                TopCat.Presheaf.germ (C := AddCommGrpCat.{0}) L.presheaf U x hx s) =
              m.norm U s ⟨x, hx⟩) ∧
          (∀ v, 0 ≤ ν v) ∧
          (∀ v, ν v = 0 ↔ v = 0) ∧
          (∀ (c : ℂ) (v : ℂ ⊗[X.presheaf.stalk x]
              (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) L.presheaf x)),
            ν (c • v) = ‖c‖ * ν v) ∧
          (∀ v w : ℂ ⊗[X.presheaf.stalk x]
              (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) L.presheaf x),
            ν (v + w) ≤ ν v + ν w) := by
  sorry

end OMA.S_mo_448862
