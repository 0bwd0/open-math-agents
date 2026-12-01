import OMAStatements.S_mo_128388
import Mathlib
open MvPolynomial
private theorem finitePolys (k : Type*) [Field k] [Finite k] (n d : ℕ) :
    Set.Finite {f : MvPolynomial (Fin n) k | f.totalDegree ≤ d} := by
  classical
  let T := restrictTotalDegree (Fin n) k d
  letI : Finite T := Module.finite_of_finite k
  letI : Finite {f : MvPolynomial (Fin n) k | f.totalDegree ≤ d} :=
    Finite.of_injective (fun f => (⟨f.1, (mem_restrictTotalDegree (Fin n) d f.1).mpr f.2⟩ : T)) (by
      intro a b hab
      have hv : a.val = b.val := congrArg (fun z : T => z.val) hab
      exact Subtype.ext hv)
  exact Set.toFinite _

theorem OMA.solution : type_of% @OMA.S_mo_128388.main := by
  classical
  intro k _ _ n d
  let P := MvPolynomial (Fin n) k
  let S := {s : Set P | (∀ f ∈ s, MvPolynomial.totalDegree f ≤ d) ∧ Ideal.span s ≠ ⊤}
  have hS : S.Finite := (finitePolys k n d).finite_subsets.subset (by intro s hs; exact hs.1)
  letI : Fintype S := hS.fintype
  have hex (s : S) := Ideal.exists_le_maximal (Ideal.span s.val) s.property.2
  choose M hM hle using hex
  have hfin (s : S) : Module.Finite k (P ⧸ M s) := by
    letI := hM s
    letI := Ideal.Quotient.field (M s)
    exact RingHom.finite_algebraMap.mp (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr
      (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (P ⧸ M s))))
  let deg (s : S) := Module.finrank k (P ⧸ M s)
  refine ⟨Finset.univ.sup deg, ?_⟩
  intro s hs hp
  let a : S := ⟨s, hs, hp⟩
  exact ⟨M a, hM a, hle a, hfin a, Finset.le_sup (f := deg) (Finset.mem_univ a)⟩
