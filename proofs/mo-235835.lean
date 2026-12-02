import OMAStatements.S_mo_235835
import Mathlib

theorem OMA.pow_le (G : Type) [Group G] (n : ℕ) (hn : n ≠ 0) :
    OMA.S_mo_235835.augIdeal G ^ n ≤ OMA.S_mo_235835.augIdeal G := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Submodule.pow_succ]
  exact Submodule.mul_le.2 fun r _ s hs => (OMA.S_mo_235835.augIdeal G).mul_mem_left r hs

theorem OMA.key (G : Type) [Group G] (n : ℕ) (hn : n ≠ 0)
    (y : MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ n) :
    y ∈ (OMA.S_mo_235835.augIdeal G).map (Ideal.Quotient.mk (OMA.S_mo_235835.augIdeal G ^ n)) ↔
      y ^ n = 0 := by
  constructor
  · intro hy
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Submodule.pow_mem_pow _ ha n
  · intro hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hy
    have h1 : a ^ n ∈ OMA.S_mo_235835.augIdeal G := OMA.pow_le G n hn hy
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker] at h1 ⊢
    rw [map_pow] at h1
    exact pow_eq_zero_iff hn |>.1 h1

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have : Subsingleton (MonoidAlgebra ℚ G ⧸ OMA.S_mo_235835.augIdeal G ^ 0) := by
      rw [Ideal.Quotient.subsingleton_iff, Submodule.pow_zero, Ideal.one_eq_top]
    rw [Subsingleton.elim (f x) 0, Subsingleton.elim x 0]
  · have hn : n ≠ 0 := h.ne'
    rw [OMA.key G n hn, OMA.key G n hn, ← map_pow, map_eq_zero_iff f f.injective]
