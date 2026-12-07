import OMAStatements.S_mo_477425
import Mathlib

namespace OMA.D477425
open Polynomial

abbrev K0 := RatFunc (ZMod 2)

noncomputable def t0 : K0 := RatFunc.X

theorem two_K0 : (2 : K0) = 0 := by
  have : ((2 : ℕ) : K0) = 0 := CharP.cast_eq_zero K0 2
  exact_mod_cast this

theorem not_sq (c : K0) : c * c ≠ t0 := by
  intro h
  have hd := RatFunc.denom_ne_zero c
  have hc : c = algebraMap (ZMod 2)[X] K0 (RatFunc.num c) / algebraMap (ZMod 2)[X] K0 (RatFunc.denom c) :=
    (RatFunc.num_div_denom c).symm
  have hd' : algebraMap (ZMod 2)[X] K0 (RatFunc.denom c) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hd
  have key : RatFunc.num c * RatFunc.num c = X * (RatFunc.denom c * RatFunc.denom c) := by
    apply IsFractionRing.injective (ZMod 2)[X] K0
    rw [map_mul, map_mul, map_mul]
    rw [hc] at h
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hd' hd')] at h
    rw [h, t0, RatFunc.algebraMap_X]
  have hn : RatFunc.num c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at key
    have := mul_ne_zero X_ne_zero (mul_ne_zero hd hd)
    exact this key.symm
  have e1 := congrArg natDegree key
  rw [natDegree_mul hn hn, natDegree_mul X_ne_zero (mul_ne_zero hd hd), natDegree_mul hd hd,
    natDegree_X] at e1
  omega

end OMA.D477425
namespace OMA.D477425
open Polynomial

noncomputable section

def g0 : K0[X] := X ^ 2 - C t0
def f0 : K0[X] := g0 ^ 2

abbrev B0 := AdjoinRoot f0

theorem g0_natDegree : g0.natDegree = 2 := by
  unfold g0; compute_degree!

theorem g0_ne : g0 ≠ 0 := by
  intro h; have := g0_natDegree; rw [h] at this; simp at this

theorem f0_ne : f0 ≠ 0 := pow_ne_zero _ g0_ne

theorem g0_irr : Irreducible g0 := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [g0_natDegree]; norm_num
  · intro c hc
    rw [IsRoot, g0, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero, pow_two] at hc
    exact not_sq c hc

def e0 : B0 := AdjoinRoot.mk f0 g0

theorem e0_sq : e0 * e0 = 0 := by
  rw [e0, ← map_mul, ← pow_two]
  exact AdjoinRoot.mk_self

theorem e0_ne : e0 ≠ 0 := by
  rw [e0, Ne, AdjoinRoot.mk_eq_zero, f0, pow_two]
  intro h
  have h1 : g0 ∣ 1 := by
    obtain ⟨q, hq⟩ := h
    refine ⟨q, ?_⟩
    have h2 : g0 * 1 = g0 * (g0 * q) := by rw [mul_one, ← mul_assoc]; exact hq
    exact mul_left_cancel₀ g0_ne h2
  exact g0_irr.not_isUnit (isUnit_of_dvd_one h1)

def m0 : Ideal B0 := Ideal.span {e0}

theorem m0_sq (z : B0) (hz : z ∈ m0) : z * z = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  calc c * e0 * (c * e0) = c * c * (e0 * e0) := by ring
    _ = 0 := by rw [e0_sq, mul_zero]

theorem m0_unit (z : B0) (hz : z ∉ m0) : IsUnit z := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  have hnd : ¬ g0 ∣ g := by
    rintro ⟨h, rfl⟩
    apply hz
    rw [map_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hcop : IsCoprime g0 g := (g0_irr.coprime_iff_not_dvd).mpr hnd
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : AdjoinRoot.mk f0 a * e0 + AdjoinRoot.mk f0 b * AdjoinRoot.mk f0 g = 1 := by
    rw [e0, ← map_mul, ← map_mul, ← map_add, hab, map_one]
  have hu : IsUnit (1 - AdjoinRoot.mk f0 a * e0) := by
    refine isUnit_iff_exists_inv.mpr ⟨1 + AdjoinRoot.mk f0 a * e0, ?_⟩
    calc (1 - AdjoinRoot.mk f0 a * e0) * (1 + AdjoinRoot.mk f0 a * e0)
        = 1 - AdjoinRoot.mk f0 a * AdjoinRoot.mk f0 a * (e0 * e0) := by ring
      _ = 1 := by rw [e0_sq, mul_zero, sub_zero]
  have h2 : AdjoinRoot.mk f0 b * AdjoinRoot.mk f0 g = 1 - AdjoinRoot.mk f0 a * e0 := by
    rw [← h1]; ring
  have : IsUnit (AdjoinRoot.mk f0 b * AdjoinRoot.mk f0 g) := h2 ▸ hu
  exact isUnit_of_mul_isUnit_right this

theorem two_B0 : (2 : B0) = 0 := by
  have : algebraMap K0 B0 2 = 2 := map_ofNat _ 2
  rw [← this, two_K0, map_zero]

def r0 : B0 := AdjoinRoot.root f0

theorem r0_sq : r0 * r0 - algebraMap K0 B0 t0 = e0 := by
  rw [r0, e0, g0, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, pow_two]
  rfl

theorem m0_ne : m0 ≠ ⊤ := by
  intro h
  have h1 : (1 : B0) ∈ m0 := h ▸ Submodule.mem_top
  have := m0_sq 1 h1
  rw [mul_one] at this
  have hnt : Nontrivial B0 := AdjoinRoot.nontrivial f0 (by
    rw [Ne, Polynomial.degree_eq_natDegree f0_ne]
    have : f0.natDegree = 4 := by unfold f0; rw [natDegree_pow, g0_natDegree]
    rw [this]; decide)
  exact one_ne_zero this

instance : FiniteDimensional K0 B0 := (AdjoinRoot.powerBasis f0_ne).finite

end
end OMA.D477425
namespace OMA.D477425
open DirectSum

noncomputable section

section Triv
variable (k : Type*) (A : Type*) [Field k] [CommRing A] [Algebra k A]

def triv : ℤ → Submodule k A := fun i => if i = 0 then ⊤ else ⊥

variable {k A}

theorem mem_triv_zero (a : A) : a ∈ triv k A 0 := by simp [triv]

theorem eq_zero_of_mem_triv {i : ℤ} (hi : i ≠ 0) {a : A} (h : a ∈ triv k A i) : a = 0 := by
  simpa [triv, hi] using h

instance trivGM : SetLike.GradedMonoid (triv k A) where
  one_mem := mem_triv_zero 1
  mul_mem := fun i j a b ha hb => by
    by_cases hi : i = 0
    · subst hi
      by_cases hj : j = 0
      · subst hj; exact mem_triv_zero _
      · rw [eq_zero_of_mem_triv hj hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_triv hi ha, zero_mul]; exact zero_mem _

def decomp : A →ₐ[k] ⨁ i, triv k A i where
  toFun a := DirectSum.of (fun i => triv k A i) 0 ⟨a, mem_triv_zero a⟩
  map_one' := by
    rw [← DirectSum.of_zero_one]; rfl
  map_mul' a b := by
    rw [← DirectSum.of_zero_mul]; rfl
  map_zero' := by
    rw [← map_zero (DirectSum.of (fun i => triv k A i) 0)]; rfl
  map_add' a b := by
    rw [← map_add]; rfl
  commutes' r := by
    rw [DirectSum.algebraMap_apply]; rfl

instance trivGA : GradedAlgebra (triv k A) :=
  GradedAlgebra.ofAlgHom (triv k A) decomp
    (by
      ext a
      simp [decomp])
    (by
      intro i x
      by_cases hi : i = 0
      · subst hi; rfl
      · have hx : x = 0 := Subtype.ext (eq_zero_of_mem_triv hi x.2)
        subst hx
        simp)

theorem homog (I : Ideal A) : I.IsHomogeneous (triv k A) := by
  intro i r hr
  change ((DirectSum.of (fun i => triv k A i) 0 ⟨r, mem_triv_zero r⟩) i : A) ∈ I
  by_cases hi : i = 0
  · subst hi; rw [DirectSum.of_eq_same]; exact hr
  · have : (DirectSum.of (fun i => triv k A i) 0 ⟨r, mem_triv_zero r⟩) i = 0 := by
      simp [DirectSum.of_apply, Ne.symm hi]
    rw [this]; exact I.zero_mem

end Triv
end
end OMA.D477425
namespace OMA.D477425

noncomputable section

theorem key (k : Type*) (A : Type*) [Field k] [CommRing A] [Algebra k A]
    (m : Ideal A) (hm1 : ∀ z ∈ m, z * z = 0) (hm2 : ∀ z, z ∉ m → IsUnit z)
    (hne : m ≠ ⊤) (h2 : (2 : A) = 0) (r : A) (t : k)
    (hr : r * r - algebraMap k A t ∈ m) (hr' : r * r - algebraMap k A t ≠ 0) :
    ¬ ∃ S : Subalgebra k A, IsCompl S.toSubmodule
      ((OMA.S_mo_477425.gradedJacobsonRadical (triv k A) : Submodule A A).restrictScalars k) := by
  rintro ⟨S, hS⟩
  set J := OMA.S_mo_477425.gradedJacobsonRadical (triv k A) with hJ
  have hJm : J ≤ m := by
    apply sInf_le
    refine ⟨homog m, hne, ?_⟩
    intro L _ hlt
    obtain ⟨z, hzL, hzm⟩ := SetLike.exists_of_lt hlt
    exact Ideal.eq_top_of_isUnit_mem L hzL (hm2 z hzm)
  have hmJ : m ≤ J := by
    apply le_sInf
    rintro I ⟨_, hItop, hImax⟩ z hz
    by_contra hzI
    have hlt : I < I ⊔ Ideal.span {z} := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro h
      apply hzI
      rw [h]
      exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    have htop := hImax (I ⊔ Ideal.span {z}) (homog _) hlt
    have h1 : (1 : A) ∈ I ⊔ Ideal.span {z} := htop ▸ Submodule.mem_top
    obtain ⟨i, hi, w, hw, hiw⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hw
    have hsq : (a * z) * (a * z) = 0 := by
      calc (a * z) * (a * z) = a * a * (z * z) := by ring
        _ = 0 := by rw [hm1 z hz, mul_zero]
    have : (1 : A) = 2 * i - i * i := by
      have e : (1 - i) * (1 - i) = 0 := by
        rw [show 1 - i = a * z by rw [← hiw]; ring]; exact hsq
      linear_combination e
    apply hItop
    rw [Ideal.eq_top_iff_one, this]
    exact I.sub_mem (I.mul_mem_left 2 hi) (I.mul_mem_left i hi)
  have hcod := hS.codisjoint
  rw [codisjoint_iff] at hcod
  have hrmem : r ∈ S.toSubmodule ⊔ (J : Submodule A A).restrictScalars k := hcod ▸ Submodule.mem_top
  obtain ⟨s, hs, j, hj, hsj⟩ := Submodule.mem_sup.mp hrmem
  have hjm : j ∈ m := hJm hj
  have hss : s * s = r * r := by
    have e : s = r - j := by rw [← hsj]; ring
    rw [e]
    have hjj := hm1 j hjm
    calc (r - j) * (r - j) = r * r - 2 * (r * j) + j * j := by ring
      _ = r * r := by rw [h2, hjj, zero_mul, sub_zero, add_zero]
  have hw1 : s * s - algebraMap k A t ∈ S.toSubmodule :=
    S.sub_mem (S.mul_mem hs hs) (S.algebraMap_mem t)
  have hw2 : s * s - algebraMap k A t ∈ (J : Submodule A A).restrictScalars k := by
    rw [hss]; exact hmJ hr
  have := (Submodule.disjoint_def.mp hS.disjoint) _ hw1 hw2
  rw [hss] at this
  exact hr' this

end
end OMA.D477425
namespace OMA.D477425

noncomputable section

universe u₁ u₂

structure KW : Type u₁ where
  down : K0

def eqv : KW.{u₁} ≃ K0 := ⟨KW.down, KW.mk, fun _ => rfl, fun _ => rfl⟩

instance : Field KW.{u₁} := eqv.field

abbrev kk := KW.{u₁}
abbrev AA := ULift.{u₂} B0

def eK : K0 ≃+* kk.{u₁} := (eqv.ringEquiv).symm
def eB : B0 ≃+* AA.{u₂} := ULift.ringEquiv.symm

def phi : kk.{u₁} →+* AA.{u₂} :=
  eB.toRingHom.comp ((algebraMap K0 B0).comp eK.symm.toRingHom)

instance algKA : Algebra kk.{u₁} AA.{u₂} := phi.toAlgebra

theorem algKA_apply (x : K0) : algebraMap kk.{u₁} AA.{u₂} (eK x) = eB (algebraMap K0 B0 x) := rfl

instance finKA : FiniteDimensional kk.{u₁} AA.{u₂} :=
  Module.Finite.of_equiv_equiv eK.{u₁} eB.{u₂} (by ext x; rfl)

def mA : Ideal AA.{u₂} := Ideal.comap eB.{u₂}.symm.toRingHom m0

theorem mA_mem (z : AA.{u₂}) : z ∈ mA ↔ eB.symm z ∈ m0 := Iff.rfl

theorem mA_sq (z : AA.{u₂}) (hz : z ∈ mA.{u₂}) : z * z = 0 := by
  rw [mA_mem] at hz
  have := m0_sq _ hz
  apply eB.{u₂}.symm.injective
  rw [map_mul, this, map_zero]

theorem mA_unit (z : AA.{u₂}) (hz : z ∉ mA.{u₂}) : IsUnit z := by
  rw [mA_mem] at hz
  rw [← RingEquiv.apply_symm_apply eB.{u₂} z]
  exact (m0_unit _ hz).map eB.{u₂}

theorem mA_ne : mA.{u₂} ≠ ⊤ := by
  intro htop
  apply m0_ne
  rw [eq_top_iff]
  intro z _
  have : eB.{u₂} z ∈ mA.{u₂} := htop ▸ Submodule.mem_top
  rw [mA_mem] at this
  simpa using this

theorem two_AA : (2 : AA.{u₂}) = 0 := by
  apply eB.{u₂}.symm.injective
  rw [map_zero]
  change (2 : B0) = 0
  exact two_B0

theorem hrA : (⟨r0⟩ : AA.{u₂}) * ⟨r0⟩ - algebraMap kk.{u₁} AA.{u₂} (eK t0) ∈ mA.{u₂} := by
  rw [mA_mem, algKA_apply]
  change eB.{u₂}.symm (eB.{u₂} r0 * eB.{u₂} r0 - eB.{u₂} (algebraMap K0 B0 t0)) ∈ m0
  rw [← map_mul, ← map_sub, RingEquiv.symm_apply_apply, r0_sq]
  exact Ideal.subset_span rfl

theorem hrA' : (⟨r0⟩ : AA.{u₂}) * ⟨r0⟩ - algebraMap kk.{u₁} AA.{u₂} (eK t0) ≠ 0 := by
  rw [algKA_apply]
  change eB.{u₂} r0 * eB.{u₂} r0 - eB.{u₂} (algebraMap K0 B0 t0) ≠ 0
  rw [← map_mul, ← map_sub, r0_sq]
  intro h0
  exact e0_ne (eB.{u₂}.injective (h0.trans (map_zero eB.{u₂}).symm))

theorem final : ¬ ∃ S : Subalgebra kk.{u₁} AA.{u₂}, IsCompl S.toSubmodule
      ((OMA.S_mo_477425.gradedJacobsonRadical (triv kk.{u₁} AA.{u₂}) : Submodule AA.{u₂} AA.{u₂}).restrictScalars kk.{u₁}) :=
  key kk.{u₁} AA.{u₂} mA.{u₂} mA_sq mA_unit mA_ne two_AA ⟨r0⟩ (eK.{u₁} t0) hrA.{u₁, u₂} hrA'.{u₁, u₂}

end
end OMA.D477425

open OMA.D477425 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_477425.main) := by
  intro h
  have hfin : ∀ i, FiniteDimensional kk (triv kk AA i) := fun i =>
    FiniteDimensional.finiteDimensional_submodule _
  obtain ⟨S, hS⟩ := h kk AA (triv kk AA) hfin
  exact final ⟨S, hS⟩
