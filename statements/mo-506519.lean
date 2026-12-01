import Mathlib

/-!
# Extending the "infinitesimal automorphism" construction of derivations to algebraic geometry
[Source](https://mathoverflow.net/questions/506519)
-/

namespace OMA.S_mo_506519

/-- The base ring `R` viewed as an `A`-module via an `R`-algebra homomorphism `p : A →ₐ[R] R`. -/
def PointModule {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (_p : A →ₐ[R] R) : Type _ := R

instance {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (p : A →ₐ[R] R) :
    AddCommMonoid (PointModule p) :=
  inferInstanceAs (AddCommMonoid R)

instance {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (p : A →ₐ[R] R) :
    Module R (PointModule p) :=
  inferInstanceAs (Module R R)

instance {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (p : A →ₐ[R] R) :
    Module A (PointModule p) :=
  Module.compHom R p.toRingHom

instance {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (p : A →ₐ[R] R) :
    IsScalarTower R A (PointModule p) where
  smul_assoc r a x := by
    let x' : R := x
    change p (r • a) * x' = r * (p a * x')
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_assoc]
    rfl

/-- The group of infinitesimal `R`-algebra automorphisms of `DualNumber A` fixing `ε` and
reducing to the identity modulo `ε`. -/
def InfinitesimalAut (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    Subgroup (DualNumber A ≃ₐ[R] DualNumber A) where
  carrier := { Φ | Φ DualNumber.eps = DualNumber.eps ∧ ∀ x : DualNumber A, (Φ x).fst = x.fst }
  mul_mem' {Φ Ψ} hΦ hΨ := ⟨by simp [hΦ.1, hΨ.1], fun x => by simp [hΦ.2, hΨ.2]⟩
  one_mem' := ⟨rfl, fun _ => rfl⟩
  inv_mem' {Φ} hΦ :=
    ⟨by
      calc
        Φ.symm DualNumber.eps = Φ.symm (Φ DualNumber.eps) := by rw [hΦ.1]
        _ = DualNumber.eps := Φ.symm_apply_apply _,
     fun x => by
      have h := hΦ.2 (Φ.symm x)
      rw [Φ.apply_symm_apply] at h
      exact h.symm⟩

theorem main :
    ∀ (R A : Type*) [CommRing R] [CommRing A] [Algebra R A],
      (∀ p : A →ₐ[R] R,
        ∃ e₁ : { φ : A →ₐ[R] DualNumber R // (TrivSqZeroExt.fstHom R R R).comp φ = p } ≃
          Derivation R A (PointModule p),
          ∀ φ a, (e₁ φ) a = (φ.1 a).snd) ∧
      (∃ e₂ : InfinitesimalAut R A ≃* Multiplicative (Derivation R A A),
        ∀ Φ a, Multiplicative.toAdd (e₂ Φ) a = (Φ.1 (TrivSqZeroExt.inl a)).snd) := by
  sorry

end OMA.S_mo_506519
