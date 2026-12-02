import OMAStatements.S_arxiv_2402_15621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15621.main := by
  intro E V K _ _ _ k c x e u w hne hf v
  have key : ∀ z : Fin k → V,
      (OMA.S_arxiv_2402_15621.cutDistance c u v z : K) - OMA.S_arxiv_2402_15621.cutDistance c w v z =
        (if c e u = c e v then -1 else 1) * (if ∀ i, c e (z i) = c e v then 1 else 0) := by
    intro z
    unfold OMA.S_arxiv_2402_15621.cutDistance
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
    · by_cases h1 : c e u = c e v
      · have h2 : ¬ c e w = c e v := by rw [← h1]; exact fun h => hne h.symm
        by_cases hA : ∀ i, c e (z i) = c e v <;> simp [h1, h2, hA]
      · have h2 : c e w = c e v := by
          cases hu : c e u <;> cases hw : c e w <;> cases hv : c e v <;> simp_all
        by_cases hA : ∀ i, c e (z i) = c e v <;> simp [h1, h2, hA]
    · intro f _ hfe
      rw [hf f hfe, sub_self]
    · intro h; exact absurd (Finset.mem_univ e) h
  unfold OMA.S_arxiv_2402_15621.contracted
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, key]
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by simp) ?_
  intro z _
  rw [Finset.prod_ite_zero, mul_assoc]
  congr 1
  simp only [Finset.mem_univ, true_implies]
  split_ifs <;> simp
