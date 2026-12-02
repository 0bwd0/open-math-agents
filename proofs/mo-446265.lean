import OMAStatements.S_mo_446265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446265.main := by
  refine ⟨?_, ?_⟩
  · intro G _ h
    obtain ⟨g, k, hg, hk, hgk⟩ := h 1 2 3 one_pos two_pos three_pos
    rw [orderOf_eq_one_iff] at hg
    subst hg
    rw [one_mul, hk] at hgk
    omega
  · intro G _ h
    have hna : ∃ a b : G, a * b ≠ b * a := by
      by_contra hc
      simp only [not_exists, ne_eq, not_not] at hc
      obtain ⟨g, k, hg, hk, hgk⟩ := h 2 2 3 (by norm_num) (by norm_num) (by norm_num)
      have h2 : (g * k) ^ 2 = 1 := by
        have h1 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
        have h3 : k ^ 2 = 1 := hk ▸ pow_orderOf_eq_one k
        rw [(Commute.mul_pow (hc g k) 2), h1, h3, one_mul]
      have := orderOf_dvd_of_pow_eq_one h2
      rw [hgk] at this
      norm_num at this
    refine ⟨?_, ?_, hna⟩
    · by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have := Fintype.ofFinite G
      obtain ⟨g, k, hg, -, -⟩ := h (Fintype.card G + 2) 2 2 (by omega) (by norm_num) (by norm_num)
      have := orderOf_le_card_univ (x := g)
      omega
    · intro hcyc
      obtain ⟨a, b, hab⟩ := hna
      exact hab (IsCyclic.commGroup.mul_comm a b)
