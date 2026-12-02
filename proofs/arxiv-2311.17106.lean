import OMAStatements.S_arxiv_2311_17106
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb0 hbe hd0 hdm
  have hm' : (0:ℤ) < (m:ℤ) := by exact_mod_cast hm
  have hdiv := Int.mul_ediv_add_emod a (m:ℤ)
  refine ⟨?_, ?_⟩
  · rintro ⟨h1, h2⟩
    simp only [OMA.S_arxiv_2311_17106.qme, OMA.S_arxiv_2311_17106.rme] at h1 h2
    subst h1 h2
    linear_combination (-(e:ℤ)) * hdiv
  · intro hcop h
    have hc : IsCoprime (m:ℤ) (e:ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact_mod_cast hcop.symm
    have key : (e:ℤ) * (a - d) = (m:ℤ) * (c - b) := by linear_combination h
    have hdvd : (m:ℤ) ∣ (e:ℤ) * (a - d) := ⟨c - b, key⟩
    obtain ⟨t, ht⟩ := hc.dvd_of_dvd_mul_left hdvd
    have ha : a = d + (m:ℤ) * t := by linarith
    have hmod : a % (m:ℤ) = d := by
      rw [ha, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt hd0 hdm
    have hq : a / (m:ℤ) = t := by
      rw [ha, Int.add_mul_ediv_left _ _ hm'.ne', Int.ediv_eq_zero_of_lt hd0 hdm]
      ring
    simp only [OMA.S_arxiv_2311_17106.qme, OMA.S_arxiv_2311_17106.rme]
    refine ⟨?_, hmod⟩
    rw [hq]
    have : (m:ℤ) * ((e:ℤ) * t) = (m:ℤ) * (c - b) := by
      rw [← key, ha]; ring
    have := mul_left_cancel₀ hm'.ne' this
    linarith
