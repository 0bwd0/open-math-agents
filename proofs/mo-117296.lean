import OMAStatements.S_mo_117296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p ℓ hp hℓ
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact p.Prime := ⟨hp⟩
  have key : ∀ n : ℤ, (ℓ : ℤ) ∣ ∑ i ∈ Finset.range p, n ^ i ↔
      ∑ i ∈ Finset.range p, ((n : ZMod ℓ)) ^ i = 0 := by
    intro n
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  constructor
  · rintro ⟨n, hn⟩
    rw [key] at hn
    set x : ZMod ℓ := (n : ZMod ℓ)
    have hxp : x ^ p = 1 := by
      have := geom_sum_mul x p
      rw [hn, zero_mul] at this
      exact (sub_eq_zero.mp this.symm)
    by_cases hx1 : x = 1
    · left
      rw [hx1] at hn
      simp at hn
      have : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp hn
      exact ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp this)
    · right
      have hord : orderOf x = p := orderOf_eq_prime hxp hx1
      have hx0 : x ≠ 0 := by
        intro h; rw [h, zero_pow hp.ne_zero] at hxp; exact zero_ne_one hxp
      have hdvd : p ∣ ℓ - 1 := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
      exact ((Nat.modEq_iff_dvd' hℓ.one_le).mpr hdvd).symm
  · rintro (h | h)
    · refine ⟨1, ?_⟩
      subst h
      simp
    · have hdvd : p ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_le).mp h.symm
      have hcard : p ∣ Fintype.card (ZMod ℓ)ˣ := by
        rw [ZMod.card_units]; exact hdvd
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hcard
      set x : ZMod ℓ := (g : ZMod ℓ)
      have hxp : x ^ p = 1 := by
        have : g ^ p = 1 := hg ▸ pow_orderOf_eq_one g
        simp [x, ← Units.val_pow_eq_pow_val, this]
      have hx1 : x ≠ 1 := by
        intro h1
        have : g = 1 := Units.ext h1
        rw [this, orderOf_one] at hg
        exact hp.one_lt.ne hg
      refine ⟨(x.val : ℤ), ?_⟩
      rw [key]
      have hc : (((x.val : ℤ)) : ZMod ℓ) = x := by simp
      rw [hc]
      have := geom_sum_mul x p
      rw [hxp, sub_self] at this
      rcases mul_eq_zero.mp this with h0 | h0
      · exact h0
      · exact absurd (sub_eq_zero.mp h0) hx1
