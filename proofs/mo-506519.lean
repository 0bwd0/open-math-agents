import OMAStatements.S_mo_506519
import Mathlib

open OMA.S_mo_506519

private theorem dualNumber_decomp {A : Type*} [CommRing A] (x : DualNumber A) :
    x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inl x.snd * DualNumber.eps := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_mul,
      TrivSqZeroExt.fst_inl, DualNumber.fst_eps, mul_zero, add_zero]
  · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, DualNumber.snd_mul,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, DualNumber.fst_eps, DualNumber.snd_eps,
      mul_one, zero_mul, add_zero, zero_add]

private theorem infinitesimalAut_apply {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (Φ : InfinitesimalAut R A) (x : DualNumber A) :
    Φ.1 x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd + (Φ.1 (TrivSqZeroExt.inl x.fst)).snd) := by
  conv_lhs => rw [dualNumber_decomp x]
  rw [map_add, map_mul, Φ.2.1]
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, Φ.2.2, Φ.2.2,
      DualNumber.fst_eps, mul_zero, add_zero, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  · rw [TrivSqZeroExt.snd_add, DualNumber.snd_mul, Φ.2.2, DualNumber.fst_eps,
      DualNumber.snd_eps, mul_one, mul_zero, add_zero, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, add_comm]

private def toR {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : A →ₐ[R] R}
    (x : PointModule p) : R := x

private noncomputable def punctualEquiv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    (p : A →ₐ[R] R) :
    { φ : A →ₐ[R] DualNumber R // (TrivSqZeroExt.fstHom R R R).comp φ = p } ≃
      Derivation R A (PointModule p) where
  toFun φ :=
    { toFun := fun a => (φ.1 a).snd
      map_add' := fun x y => by
        rw [map_add, TrivSqZeroExt.snd_add]
        rfl
      map_smul' := fun r x => by
        change (φ.1 (r • x)).snd = r • (φ.1 x).snd
        rw [map_smul]
        rfl
      map_one_eq_zero' := by
        change (φ.1 1).snd = 0
        rw [map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun a b => by
        have ha : (φ.1 a).fst = p a := AlgHom.congr_fun φ.2 a
        have hb : (φ.1 b).fst = p b := AlgHom.congr_fun φ.2 b
        change (φ.1 (a * b)).snd = p a * (φ.1 b).snd + p b * (φ.1 a).snd
        rw [map_mul, DualNumber.snd_mul, ha, hb]
        ring }
  invFun D :=
    ⟨{ toFun := fun a => TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (toR (D a))
       map_one' := by
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
             add_zero, map_one, TrivSqZeroExt.fst_one]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
             zero_add, TrivSqZeroExt.snd_one]
           exact congrArg toR D.map_one_eq_zero
       map_mul' := fun a b => by
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
             add_zero, map_mul, TrivSqZeroExt.fst_mul,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             DualNumber.snd_mul,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
           have hleib : toR (D (a * b)) = p a * toR (D b) + p b * toR (D a) := D.leibniz a b
           rw [hleib]
           ring
       map_zero' := by
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
             add_zero, map_zero, TrivSqZeroExt.fst_zero]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
             zero_add, TrivSqZeroExt.snd_zero]
           exact congrArg toR (map_zero D)
       map_add' := fun a b => by
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
             add_zero, map_add, TrivSqZeroExt.fst_add,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.snd_add,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
           exact congrArg toR (D.map_add a b)
       commutes' := fun r => by
         rw [TrivSqZeroExt.algebraMap_eq_inl, p.commutes]
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
             add_zero, TrivSqZeroExt.fst_inl, Algebra.algebraMap_self, RingHom.id_apply]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
             zero_add, TrivSqZeroExt.snd_inl]
           exact congrArg toR (D.map_algebraMap r) },
     by
       ext a
       change TrivSqZeroExt.fst (TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (toR (D a))) = p a
       rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]⟩
  left_inv φ := by
    ext a
    · change TrivSqZeroExt.fst (TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (φ.1 a).snd) =
        (φ.1 a).fst
      rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
      exact (AlgHom.congr_fun φ.2 a).symm
    · change TrivSqZeroExt.snd (TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (φ.1 a).snd) =
        (φ.1 a).snd
      rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
  right_inv D := by
    ext a
    change TrivSqZeroExt.snd (TrivSqZeroExt.inl (p a) + TrivSqZeroExt.inr (toR (D a))) = toR (D a)
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]

private noncomputable def globalMulEquiv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    InfinitesimalAut R A ≃* Multiplicative (Derivation R A A) where
  toFun Φ := Multiplicative.ofAdd
    { toFun := fun a => (Φ.1 (TrivSqZeroExt.inl a)).snd
      map_add' := fun x y => by
        rw [TrivSqZeroExt.inl_add, map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun r x => by
        change (Φ.1 (TrivSqZeroExt.inl (r • x))).snd = r • (Φ.1 (TrivSqZeroExt.inl x)).snd
        have h : (TrivSqZeroExt.inl (r • x) : DualNumber A) = r • TrivSqZeroExt.inl x := by
          apply TrivSqZeroExt.ext
          · rw [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_inl]
          · rw [TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_inl, smul_zero]
        rw [h, map_smul, TrivSqZeroExt.snd_smul]
      map_one_eq_zero' := by
        change (Φ.1 (TrivSqZeroExt.inl (1 : A))).snd = 0
        have h : (TrivSqZeroExt.inl (1 : A) : DualNumber A) = 1 := rfl
        rw [h, map_one, TrivSqZeroExt.snd_one]
      leibniz' := fun a b => by
        change (Φ.1 (TrivSqZeroExt.inl (a * b))).snd =
          a • (Φ.1 (TrivSqZeroExt.inl b)).snd + b • (Φ.1 (TrivSqZeroExt.inl a)).snd
        have ha : (Φ.1 (TrivSqZeroExt.inl a)).fst = a := Φ.2.2 (TrivSqZeroExt.inl a)
        have hb : (Φ.1 (TrivSqZeroExt.inl b)).fst = b := Φ.2.2 (TrivSqZeroExt.inl b)
        have hm : (TrivSqZeroExt.inl (a * b) : DualNumber A) =
            TrivSqZeroExt.inl a * TrivSqZeroExt.inl b := by
          apply TrivSqZeroExt.ext
          · rw [TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_mul,
              TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inl]
          · rw [TrivSqZeroExt.snd_inl, DualNumber.snd_mul,
              TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
              TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, mul_zero, zero_mul, add_zero]
        rw [hm, map_mul, DualNumber.snd_mul, ha, hb, smul_eq_mul, smul_eq_mul]
        ring }
  invFun d :=
    let D := Multiplicative.toAdd d
    ⟨{ toFun := fun x => TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd + D x.fst)
       invFun := fun x => TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd - D x.fst)
       left_inv := fun x => by
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             add_sub_cancel_right]
       right_inv := fun x => by
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             sub_add_cancel]
       map_mul' := fun x y => by
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             DualNumber.snd_mul, TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             D.leibniz, smul_eq_mul, smul_eq_mul]
           ring
       map_add' := fun x y => by
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, map_add,
             TrivSqZeroExt.snd_add,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
           ring
       commutes' := fun r => by
         rw [IsScalarTower.algebraMap_apply R A (DualNumber A), TrivSqZeroExt.algebraMap_eq_inl]
         apply TrivSqZeroExt.ext
         · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
             TrivSqZeroExt.fst_inl]
         · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
             TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, zero_add, D.map_algebraMap] },
     ⟨by
        apply TrivSqZeroExt.ext
        · change (TrivSqZeroExt.inl (DualNumber.eps : DualNumber A).fst +
            TrivSqZeroExt.inr ((DualNumber.eps : DualNumber A).snd +
              D (DualNumber.eps : DualNumber A).fst)).fst = (DualNumber.eps : DualNumber A).fst
          rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
        · change (TrivSqZeroExt.inl (DualNumber.eps : DualNumber A).fst +
            TrivSqZeroExt.inr ((DualNumber.eps : DualNumber A).snd +
              D (DualNumber.eps : DualNumber A).fst)).snd = (DualNumber.eps : DualNumber A).snd
          rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            DualNumber.fst_eps, map_zero, add_zero],
      fun x => by
        change (TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr (x.snd + D x.fst)).fst = x.fst
        rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]⟩⟩
  left_inv Φ := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    exact (infinitesimalAut_apply Φ x).symm
  right_inv d := by
    apply Multiplicative.toAdd.injective
    ext a
    change TrivSqZeroExt.snd
      (TrivSqZeroExt.inl (TrivSqZeroExt.inl a : DualNumber A).fst +
       TrivSqZeroExt.inr ((TrivSqZeroExt.inl a : DualNumber A).snd +
         (Multiplicative.toAdd d) (TrivSqZeroExt.inl a : DualNumber A).fst)) =
      (Multiplicative.toAdd d) a
    rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inl, zero_add]
  map_mul' Φ Ψ := by
    apply Multiplicative.toAdd.injective
    ext a
    change ((Φ.1 (Ψ.1 (TrivSqZeroExt.inl a)))).snd =
      (Φ.1 (TrivSqZeroExt.inl a)).snd + (Ψ.1 (TrivSqZeroExt.inl a)).snd
    rw [infinitesimalAut_apply Φ (Ψ.1 (TrivSqZeroExt.inl a)),
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
      Ψ.2.2, TrivSqZeroExt.fst_inl, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_506519.main := by
  intro R A _ _ _
  refine ⟨fun p => ⟨punctualEquiv R A p, fun φ a => rfl⟩, ?_⟩
  exact ⟨globalMulEquiv R A, fun Φ a => rfl⟩
