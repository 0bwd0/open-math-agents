import OMAStatements.S_mo_179540
import Mathlib

open Polynomial in
theorem OMA.S_mo_179540.fwd (n p : ℕ) (hp : p.Prime) (A : GL (Fin n) ℤ) (hA : orderOf A = p) :
    p - 1 ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  set f := (Int.castRingHom ℚ).mapMatrix (m := Fin n) with hf
  have finj : Function.Injective f := Matrix.map_injective Int.cast_injective
  set B : Matrix (Fin n) (Fin n) ℚ := f (A : Matrix (Fin n) (Fin n) ℤ)
  have hB : orderOf B = p := by
    rw [← hA, ← orderOf_units]
    exact orderOf_injective f.toMonoidHom finj _
  have hBp : B ^ p = 1 := by rw [← hB]; exact pow_orderOf_eq_one B
  have hB1 : B ≠ 1 := by
    intro h; rw [h, orderOf_one] at hB; exact hp.one_lt.ne hB
  have hint : IsIntegral ℚ B := Matrix.isIntegral B
  set mp := minpoly ℚ B
  have hdvd : mp ∣ cyclotomic p ℚ * (X - 1) := by
    rw [cyclotomic_prime_mul_X_sub_one]
    apply minpoly.dvd
    simp [hBp]
  have hirr : Irreducible (cyclotomic p ℚ) := cyclotomic.irreducible_rat hp.pos
  by_cases hc : cyclotomic p ℚ ∣ mp
  · have h1 : (cyclotomic p ℚ).natDegree ≤ mp.natDegree :=
      natDegree_le_of_dvd hc (minpoly.ne_zero hint)
    have h2 : mp.natDegree ≤ B.charpoly.natDegree :=
      natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly B) (Matrix.charpoly_monic B).ne_zero
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h2
    rw [natDegree_cyclotomic, Nat.totient_prime hp] at h1
    omega
  · exfalso
    have hcop : IsCoprime mp (cyclotomic p ℚ) :=
      ((Irreducible.coprime_iff_not_dvd hirr).mpr hc).symm
    have h3 : mp ∣ X - 1 := hcop.dvd_of_dvd_mul_left hdvd
    have h4 : aeval B (X - 1 : ℚ[X]) = 0 :=
      aeval_eq_zero_of_dvd_aeval_eq_zero h3 (minpoly.aeval ℚ B)
    apply hB1
    simpa [sub_eq_zero] using h4

open Polynomial in
theorem OMA.S_mo_179540.root_ne_one (p : ℕ) (hp : p.Prime) :
    AdjoinRoot.root (cyclotomic p ℤ) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  intro h
  have h' : AdjoinRoot.mk (cyclotomic p ℤ) (X - 1) = 0 := by
    rw [map_sub, AdjoinRoot.mk_X, h, map_one, sub_self]
  rw [AdjoinRoot.mk_eq_zero] at h'
  have hd := natDegree_le_of_dvd h' (X_sub_C_ne_zero (1 : ℤ))
  rw [natDegree_cyclotomic, Nat.totient_prime hp, show (X - 1 : ℤ[X]) = X - C 1 by simp, natDegree_X_sub_C] at hd
  have hp2 : p = 2 := by have := hp.two_le; omega
  subst hp2
  have := eval_dvd (x := (-1 : ℤ)) h'
  simp at this

open Polynomial in
theorem OMA.S_mo_179540.root_pow (p : ℕ) (hp : p.Prime) :
    AdjoinRoot.root (cyclotomic p ℤ) ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h : AdjoinRoot.mk (cyclotomic p ℤ) (X ^ p - 1) = 0 := by
    rw [AdjoinRoot.mk_eq_zero, ← cyclotomic_prime_mul_X_sub_one]
    exact dvd_mul_right _ _
  rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h
  exact h

open Polynomial in
theorem OMA.S_mo_179540.bwd (n p : ℕ) (hp : p.Prime) (hn : p - 1 ≤ n) :
    ∃ A : GL (Fin n) ℤ, orderOf A = p := by
  have : Fact p.Prime := ⟨hp⟩
  let pb := AdjoinRoot.powerBasis' (cyclotomic.monic p ℤ)
  let R := AdjoinRoot (cyclotomic p ℤ) × (Fin (n - (p - 1)) → ℤ)
  let b : Module.Basis (Fin pb.dim ⊕ Fin (n - (p - 1))) ℤ R := pb.basis.prod (Pi.basisFun ℤ _)
  have hdim : pb.dim = p - 1 := by
    simp [pb, AdjoinRoot.powerBasis'_dim, natDegree_cyclotomic, Nat.totient_prime hp]
  have hcard : Fintype.card (Fin pb.dim ⊕ Fin (n - (p - 1))) = n := by
    simp [hdim]; omega
  let e := Fintype.equivFinOfCardEq hcard
  let F : R →ₐ[ℤ] Matrix (Fin n) (Fin n) ℤ :=
    (Matrix.reindexAlgEquiv ℤ ℤ e).toAlgHom.comp (Algebra.leftMulMatrix b)
  have Finj : Function.Injective F :=
    (Matrix.reindexAlgEquiv ℤ ℤ e).injective.comp (Algebra.leftMulMatrix_injective b)
  let x : R := (AdjoinRoot.root (cyclotomic p ℤ), 1)
  have hxp : x ^ p = 1 := by
    exact Prod.ext (by rw [Prod.pow_fst]; exact OMA.S_mo_179540.root_pow p hp)
      (by rw [Prod.pow_snd]; exact one_pow p)
  have hx1 : x ≠ 1 := by
    intro h
    exact OMA.S_mo_179540.root_ne_one p hp (congrArg Prod.fst h)
  have hox : orderOf x = p := orderOf_eq_prime hxp hx1
  have hu : IsUnit (F x) :=
    ((isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hxp⟩).isUnit).map F
  refine ⟨hu.unit, ?_⟩
  rw [← orderOf_units, IsUnit.unit_spec]
  exact (orderOf_injective F.toMonoidHom Finj x).trans hox

theorem OMA.solution : type_of% @OMA.S_mo_179540.main := by
  intro n p hp
  exact ⟨fun ⟨A, hA⟩ => OMA.S_mo_179540.fwd n p hp A hA,
    fun h => OMA.S_mo_179540.bwd n p hp h⟩
