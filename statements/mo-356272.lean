import Mathlib

/-! # Generalising injective modules
https://mathoverflow.net/questions/356272

We test extension first into finite free ambient modules (FP-injectivity),
then into the regular module (F-injectivity), then just against regular
scalar multiplications, which gives divisibility.
-/
namespace OMA.S_mo_356272
universe u

def FPInjective (R Q : Type u) [Ring R] [AddCommGroup Q] [Module R Q] : Prop :=
  ∀ (X Y : Type u) [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    [Module.Finite R X] [Module.Finite R Y] [Module.Free R Y]
    (i : X →ₗ[R] Y), Function.Injective i → ∀ g : X →ₗ[R] Q,
      ∃ h : Y →ₗ[R] Q, ∀ x, h (i x) = g x

def FInjective (R Q : Type u) [Ring R] [AddCommGroup Q] [Module R Q] : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module R X] [Module.Finite R X]
    (i : X →ₗ[R] R), Function.Injective i → ∀ g : X →ₗ[R] Q,
      ∃ h : R →ₗ[R] Q, ∀ x, h (i x) = g x

def Divisible (R Q : Type u) [Ring R] [AddCommGroup Q] [Module R Q] : Prop :=
  ∀ r : R, Function.Injective (fun a : R => a * r) → Function.Surjective (fun x : Q => r • x)

theorem main : ∀ (R Q : Type u) [Ring R] [AddCommGroup Q] [Module R Q],
    (Module.Injective R Q → FPInjective R Q) ∧
    (FPInjective R Q → FInjective R Q) ∧ (FInjective R Q → Divisible R Q) := by sorry
end OMA.S_mo_356272
