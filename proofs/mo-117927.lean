import OMAStatements.S_mo_117927
import Mathlib
open OMA.S_mo_117927 Polynomial IntermediateField
private lemma test (F : Type*) [Field F] {K : Type*} [Field K] [Algebra F K] [FiniteDimensional F K]
    (x : K) : (Irreducible (Algebra.lmul F K x).charpoly ↔ F⟮x⟯ = ⊤) ∧
    (Irreducible (Algebra.lmul F K x).charpoly → (Algebra.lmul F K x).charpoly = minpoly F x) := by
  let p := (Algebra.lmul F K x).charpoly
  change (Irreducible p ↔ _) ∧ (Irreducible p → p = _)
  have hi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hm := minpoly.monic hi
  have hc : p.Monic := LinearMap.charpoly_monic _
  have hd : minpoly F x ∣ p := minpoly.dvd F x (Algebra.aeval_self_charpoly_lmul x)
  have hn : p.natDegree = Module.finrank F K := LinearMap.charpoly_natDegree _
  have hf := IntermediateField.adjoin.finrank hi
  have eqn (h : Irreducible p) : p = minpoly F x := by
    have ha := (minpoly.irreducible hi).associated_of_dvd h hd
    exact eq_of_monic_of_dvd_of_natDegree_le hm hc hd (natDegree_le_of_dvd ha.dvd' hm.ne_zero)
  refine ⟨⟨?_, ?_⟩, eqn⟩
  · intro h
    have hdg : Module.finrank F F⟮x⟯ = Module.finrank F K := by rw [hf, ← eqn h, hn]
    apply IntermediateField.finrank_eq_one_iff_eq_top.mp
    have ht := Module.finrank_mul_finrank F F⟮x⟯ K
    rw [hdg] at ht
    have hp := Module.finrank_pos (R := F) (M := K)
    nlinarith only [ht, hp, Nat.zero_le (Module.finrank F⟮x⟯ K)]
  · intro h
    rw [h] at hf
    have ht : Module.finrank F (⊤ : IntermediateField F K) = Module.finrank F K := IntermediateField.topEquiv.toLinearEquiv.finrank_eq
    have eqn' := eq_of_monic_of_dvd_of_natDegree_le hm hc hd (by rw [hn, ← hf, ht])
    rw [eqn']
    exact minpoly.irreducible hi
theorem OMA.solution : type_of% @OMA.S_mo_117927.main := by
  intro K _ _ _ _ b
  constructor
  · obtain ⟨x,hx⟩ := Field.exists_primitive_element ℚ K
    refine ⟨fun i => b.repr x i, ?_⟩
    rw [b.sum_repr]
    exact (test ℚ x).1.mpr hx
  · intro x
    refine ⟨(test ℚ x).1, fun h => ⟨(test ℚ x).2 h, ?_⟩⟩
    rw [candidatePoly, LinearMap.charpoly_natDegree, IsGalois.card_aut_eq_finrank]
