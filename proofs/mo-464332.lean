import OMAStatements.S_mo_464332
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_464332.main := by
  intro G _ _ hnt H
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (n := Nat.card G)
    (by have := Finite.one_lt_card (α := G); omega)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) p hpd
  have hx1 : x ≠ 1 := by
    intro h; rw [h, orderOf_one] at hx; exact hp.one_lt.ne hx
  have hexp : ∀ g : G, g ^ p = 1 := by
    intro g
    by_cases hg : g = 1
    · simp [hg]
    obtain ⟨φ, hφ⟩ := H x g hx1 hg
    have : orderOf g = p := by
      rw [← hφ, ← hx]; exact orderOf_injective φ.toMonoidHom φ.injective x
    rw [← this]; exact pow_orderOf_eq_one g
  have hpg : IsPGroup p G := fun g => ⟨1, by simpa using hexp g⟩
  have := hpg.center_nontrivial
  obtain ⟨⟨z, hz⟩, hz1⟩ := exists_ne (1 : Subgroup.center G)
  have hz1' : z ≠ 1 := fun h => hz1 (Subtype.ext h)
  have hcen : ∀ a : G, ∀ b : G, a * b = b * a := by
    intro a b
    by_cases ha : a = 1
    · simp [ha]
    obtain ⟨φ, hφ⟩ := H z a hz1' ha
    subst hφ
    have hc := Subgroup.mem_center_iff.mp hz (φ.symm b)
    calc φ z * b = φ (z * φ.symm b) := by simp
      _ = φ (φ.symm b * z) := by rw [← hc]
      _ = b * φ z := by simp
  exact ⟨p, hp, hexp, hcen⟩
