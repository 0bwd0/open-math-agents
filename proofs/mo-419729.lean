import OMAStatements.S_mo_419729
import Mathlib
open OMA.S_mo_419729
universe u
private noncomputable def vel {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (w : KaehlerDifferential k A) : Velocity (k := k) A where
  eval _ _ _ D := D w
  naturality := by intros; rfl
private theorem vn {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] (v : Velocity (k := k) A) {M : Type u} [AddCommGroup M] [Module A M] (D : KaehlerDifferential k A →ₗ[A] M) : v.eval M D = D (v.eval _ LinearMap.id) := by
  simpa using v.naturality _ _ LinearMap.id D
private theorem pv {k : Type u} [CommRing k] (F : Frames k) {i j : F.I} (h : F.U j ≤ F.U i) (v : Velocity (k := k) (R F i)) : pullVelocity F h v = pull F h (v.eval _ LinearMap.id) := by
  letI : Algebra (R F i) (R F j) := (baseMap F h).toRingHom.toAlgebra
  letI : IsScalarTower k (R F i) (R F j) := IsScalarTower.of_algebraMap_eq fun a => ((baseMap F h).commutes a).symm
  exact vn v (KaehlerDifferential.map k k (R F i) (R F j))
theorem OMA.solution : type_of% @OMA.S_mo_419729.main := by
  intro k _ F
  let fw : JetSplitting F → Ehresmann F := fun J => ⟨fun i a b => vel (J.val i a b), J.property⟩
  let bw : Ehresmann F → JetSplitting F := fun H => ⟨fun i a b => (H.val i a b).eval _ LinearMap.id, by
    intro i j h a b
    simpa only [pv] using H.property i j h a b⟩
  refine ⟨{ toFun := fw, invFun := bw, left_inv := fun J => rfl, right_inv := ?_ }, ?_, ?_⟩
  · intro H
    apply Subtype.ext
    funext i a b
    change vel ((H.val i a b).eval _ LinearMap.id) = H.val i a b
    generalize H.val i a b = v
    cases v with
    | mk e n =>
      unfold vel
      congr 1
      funext M g m D
      exact (vn (Velocity.mk e n) D).symm
  · intros; rfl
  · intro J i f s a
    simp only [covariant, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_sub, Finset.smul_sum, mul_smul]
    abel
