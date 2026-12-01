import OMAStatements.S_mo_234334
import Mathlib
open Polynomial OMA.S_mo_234334
private theorem alg {g : ℤ[X]} {l r : ℚ} {a : ℝ} (H : Isolates g l r a) : IsAlgebraic ℚ a := by
  refine ⟨g.map (Int.castRingHom ℚ), ?_, ?_⟩
  · intro eq
    exact H.1.ne_zero ((Polynomial.map_injective _ (Int.cast_injective : Function.Injective (Int.cast : ℤ → ℚ))) (eq.trans (Polynomial.map_zero _).symm))
  · rw [aeval_def, eval₂_map, RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]
    exact H.2.2.2.1
private theorem param {a b : ℝ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ (t : ℝ) (u v : ℚ[X]), aeval t u = a ∧ aeval t v = b := by
  let K := IntermediateField.adjoin ℚ ({a,b} : Set ℝ)
  have hfin : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  obtain ⟨z,hz⟩ := Field.exists_primitive_element ℚ K
  have hall (w : K) : ∃ p : ℚ[X], aeval z p = w := by
    change w ∈ (aeval z : ℚ[X] →ₐ[ℚ] K).range
    rw [← Algebra.adjoin_singleton_eq_range_aeval, ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic z), hz]
    trivial
  obtain ⟨u,hu⟩ := hall ⟨a, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  obtain ⟨v,hv⟩ := hall ⟨b, IntermediateField.subset_adjoin ℚ _ (by simp)⟩
  exact ⟨z,u,v,(aeval_algHom_apply K.val z u).trans (congrArg K.val hu),(aeval_algHom_apply K.val z v).trans (congrArg K.val hv)⟩
private theorem ev (t : ℝ) (u : ℚ[X]) (g : ℤ[X]) :
    aeval t (g.eval₂ (Int.castRingHom ℚ[X]) u) = aeval (aeval t u) g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simpa [aeval_def, eval₂_add] using congrArg₂ (· + ·) hp hq
  | monomial n c =>
    simp [aeval_def, eval₂_monomial]
    exact Or.inl (map_intCast (aeval t : ℚ[X] →ₐ[ℚ] ℝ) c)
private theorem evsub (t : ℝ) (u v : ℚ[X]) (f : Polynomial (Polynomial ℤ)) :
    aeval t (subst f u v) = f.eval₂ (eval₂RingHom (Int.castRingHom ℝ) (aeval t v)) (aeval t u) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simpa [subst, eval₂_add] using congrArg₂ (· + ·) hp hq
  | monomial i c =>
    simp [subst, eval₂_monomial, aeval_def]
    exact Or.inl (ev t v c)
theorem OMA.solution : type_of% @OMA.S_mo_234334.main := by
  intro g h l r m n a b A B f s
  constructor
  · intro hs
    obtain ⟨t,u,v,hu,hv⟩ := param (alg A) (alg B)
    refine ⟨u,v,t,?_,?_,?_,?_,?_,?_,?_⟩ <;> simp only [ev, evsub, hu, hv]
    · exact A.2.2.2.1
    · exact B.2.2.2.1
    · exact A.2.1
    · exact A.2.2.1
    · exact B.2.1
    · exact B.2.2.1
    · exact hs
  · rintro ⟨u,v,t,gu,gv,ul,ur,vl,vr,hs⟩
    rw [ev] at gu gv
    rwa [evsub,A.2.2.2.2 _ ul ur gu,B.2.2.2.2 _ vl vr gv] at hs
