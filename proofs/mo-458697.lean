import OMAStatements.S_mo_458697
import Mathlib
open CategoryTheory
universe u
 theorem OMA.solution : type_of% @OMA.S_mo_458697.main := by
  intro κ
  let I := Set κ.out
  let R := MvPolynomial I ℚ
  let K := FractionRing R
  have hinj : Function.Injective (fun i : I => algebraMap R K (MvPolynomial.X i)) :=
    (IsFractionRing.injective R K).comp MvPolynomial.X_injective
  have hlt : κ < Cardinal.mk K := by
    calc
      κ < Cardinal.mk I := by simpa [I] using Cardinal.cantor κ
      _ ≤ Cardinal.mk K := Cardinal.mk_le_of_injective hinj
  let A := CommRingCat.of (Polynomial K)
  let B := CommRingCat.of K
  let f : A ⟶ B := CommRingCat.ofHom (Polynomial.evalRingHom 0)
  let g : A ⟶ B := CommRingCat.ofHom (Polynomial.evalRingHom 1)
  refine ⟨A, B, f, g, ?_, ?_⟩
  · intro eq
    have h := congrArg (fun p : A ⟶ B => p.hom Polynomial.X) eq
    change Polynomial.eval 0 (Polynomial.X : Polynomial K) = Polynomial.eval 1 Polynomial.X at h
    exact zero_ne_one (by simpa only [Polynomial.eval_X] using h : (0 : K) = 1)
  · intro T hT h
    by_cases ht : Subsingleton T
    · exact CommRingCat.hom_ext (RingHom.ext fun _ => ht.elim _ _)
    · haveI := not_subsingleton_iff_nontrivial.mp ht
      exact (not_le_of_gt hlt ((Cardinal.mk_le_of_injective h.hom.injective).trans hT)).elim
