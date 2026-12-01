import OMAStatements.S_mo_464332

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_464332.main := by
  intro G _ _ hG ht
  letI : Nontrivial G := hG
  have hn : Nat.card G ≠ 1 := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card.ne'
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime hn
  have hpd : p ∣ Nat.card G := Nat.minFac_dvd _
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpd
  have hz₁ : z ≠ 1 := fun he => hp.ne_one (by simpa [he] using hz.symm)
  have hord (g : G) (hg : g ≠ 1) : orderOf g = p := by
    obtain ⟨e, he⟩ := ht z g hz₁ hg
    rw [← he, e.orderOf_eq, hz]
  refine ⟨p, hp, ?_, ?_⟩
  · intro g
    by_cases hg : g = 1
    · simp [hg]
    · rw [← hord g hg, pow_orderOf_eq_one]
  · have hfac : Nat.card G = p ^ (Nat.card G).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (Nat.card_pos (α := G)).ne'
      intro q hq hd
      letI : Fact q.Prime := ⟨hq⟩
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hd
      have hg₁ : g ≠ 1 := fun he => hq.ne_one (by simpa [he] using hg.symm)
      exact hg.symm.trans (hord g hg₁)
    have hpG : IsPGroup p G := IsPGroup.of_card hfac
    letI : Nontrivial (center G) := hpG.center_nontrivial
    obtain ⟨c, hc⟩ := exists_ne (1 : center G)
    have hc₁ : (c : G) ≠ 1 := fun he => hc (Subtype.ext he)
    intro a b
    by_cases ha : a = 1
    · simp [ha]
    · obtain ⟨e, he⟩ := ht c a hc₁ ha
      have ht := mem_center_iff.mp c.property (e.symm b)
      have hh := congrArg e ht
      simpa [he, eq_comm, map_mul] using hh
