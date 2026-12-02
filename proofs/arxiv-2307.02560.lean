import OMAStatements.S_arxiv_2307_02560
import Mathlib

namespace OMA.S_arxiv_2307_02560

private lemma disproof_aux : ¬ (type_of% @OMA.S_arxiv_2307_02560.main) := by
  intro h
  have hhr : hilbertRing 1 ((2 : ℕ) : ℤ) = 3 := by decide
  obtain ⟨gamma, _, hleast⟩ :=
    h ℂ 1 2 1 (by decide) (by decide) (by decide) (by rw [hhr]; decide)
  have hmem : predicted 1 2 1 gamma := hleast.1
  rcases hmem with ⟨he, hineq⟩
  simp only [Nat.reduceSub, Finset.range_zero, Finset.sum_empty] at hineq
  have hgt : 2 ≤ hilbertRing 1 ((2 : ℕ) + gamma) := by
    simp only [hilbertRing]
    have hnonneg : (0 : ℤ) ≤ (2 : ℕ) + gamma := by omega
    rw [if_pos hnonneg]
    have htoNat : ((2 : ℕ) + (gamma : ℤ)).toNat = 2 + gamma := by omega
    rw [htoNat, Nat.choose_one_right]
    omega
  omega

end OMA.S_arxiv_2307_02560

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_02560.main) :=
  OMA.S_arxiv_2307_02560.disproof_aux
