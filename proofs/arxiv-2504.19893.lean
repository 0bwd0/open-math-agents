import OMAStatements.S_arxiv_2504_19893
import Mathlib

open MvPolynomial in
theorem OMA.prodDiffDvd {R ι : Type} [CommRing R] (x y : R) (z : ι → R) (s : Finset ι) :
    (x - y) ∣ (∏ t ∈ s, (x - z t)) - ∏ t ∈ s, (y - z t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : (x - z a) * (∏ t ∈ s, (x - z t)) - (y - z a) * (∏ t ∈ s, (y - z t))
        = (x - z a) * ((∏ t ∈ s, (x - z t)) - ∏ t ∈ s, (y - z t))
          + (x - y) * ∏ t ∈ s, (y - z t) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right _ _)

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19893.main := by
  intro K _ ℓ G T C _ hcomp i j hij
  obtain ⟨c, hcT, hC⟩ := hcomp
  have notT : ∀ v, v ∈ C → v ∉ T := by
    intro v hv
    obtain ⟨p⟩ := (hC v).1 hv
    cases hp : p.reverse with
    | nil => exact hcT
    | cons h _ => exact h.2.1
  have clos : ∀ a b, a ∈ C → G.Adj a b → b ∉ T → b ∈ C := by
    intro a b ha hab hb
    exact (hC b).2 (((hC a).1 ha).trans (SimpleGraph.Adj.reachable ⟨hab, notT a ha, hb⟩))
  show (X i - X j : MvPolynomial (Fin ℓ) K) ∣ OMA.S_arxiv_2504_19893.sepDer K T C (X i - X j)
  simp only [OMA.S_arxiv_2504_19893.sepDer, map_sub, mkDerivation_X]
  by_cases hi : i ∈ C <;> by_cases hj : j ∈ C
  · simp only [hi, hj, if_true]
    exact OMA.prodDiffDvd _ _ _ _
  · simp only [hi, hj, if_true, if_false, sub_zero]
    have hjT : j ∈ T := by
      by_contra h
      exact hj (clos i j hi hij h)
    exact Finset.dvd_prod_of_mem _ hjT
  · simp only [hi, hj, if_true, if_false, zero_sub]
    have hiT : i ∈ T := by
      by_contra h
      exact hi (clos j i hj hij.symm h)
    rw [dvd_neg, ← neg_sub, neg_dvd]
    exact Finset.dvd_prod_of_mem _ hiT
  · simp [hi, hj]
