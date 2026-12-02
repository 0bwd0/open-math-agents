import OMAStatements.S_mo_201935
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201935.main := by
  have hsum : ∀ a b c : ℕ, a ^ 2 + b ^ 2 = c ^ 2 →
      (a : ZMod (c ^ 2)) ^ 2 + (b : ZMod (c ^ 2)) ^ 2 = 0 := by
    intro a b c h
    have h1 := congrArg (Nat.cast : ℕ → ZMod (c ^ 2)) h
    have h2 : ((c ^ 2 : ℕ) : ZMod (c ^ 2)) = 0 := ZMod.natCast_self (c ^ 2)
    rw [h2] at h1
    push_cast at h1
    exact h1
  refine ⟨?_, ?_⟩
  · intro a b c h
    refine ⟨(a : ZMod (c ^ 2)) + b, ?_⟩
    linear_combination hsum a b c h
  · intro a b c h hab
    have hs := hsum a b c h
    have hodd : Odd c := by
      by_contra hc
      rw [Nat.not_odd_iff_even] at hc
      rcases Nat.even_or_odd a with ha | ha
      · rcases Nat.even_or_odd b with hb | hb
        · exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) ha.two_dvd hb.two_dvd hab
        · obtain ⟨i, rfl⟩ := ha
          obtain ⟨j, rfl⟩ := hb
          obtain ⟨m, rfl⟩ := hc
          ring_nf at h
          omega
      · rcases Nat.even_or_odd b with hb | hb
        · obtain ⟨i, rfl⟩ := ha
          obtain ⟨j, rfl⟩ := hb
          obtain ⟨m, rfl⟩ := hc
          ring_nf at h
          omega
        · obtain ⟨i, rfl⟩ := ha
          obtain ⟨j, rfl⟩ := hb
          obtain ⟨m, rfl⟩ := hc
          ring_nf at h
          omega
    have hcop : Nat.Coprime (a ^ 2) (c ^ 2) := by
      rw [← h]
      have : Nat.Coprime (a ^ 2) (b ^ 2) := Nat.Coprime.pow 2 2 hab
      simpa using this
    have hcop' : Nat.Coprime (b ^ 2) (c ^ 2) := by
      rw [← h]
      have : Nat.Coprime (b ^ 2) (a ^ 2) := Nat.Coprime.pow 2 2 hab.symm
      simpa using this
    have ha : IsUnit ((a ^ 2 : ℕ) : ZMod (c ^ 2)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have hb : IsUnit ((b ^ 2 : ℕ) : ZMod (c ^ 2)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop'
    have h2 : IsUnit (((2 : ℕ) : ZMod (c ^ 2))) :=
      (ZMod.isUnit_iff_coprime _ _).mpr ((Nat.coprime_two_left.mpr hodd).pow_right 2)
    push_cast at ha hb h2
    constructor
    · rintro ⟨x, hx⟩
      have hx4 : IsUnit (x ^ 4) := by
        have : x ^ 4 = (a : ZMod (c ^ 2)) ^ 2 * (b : ZMod (c ^ 2)) ^ 2 := by
          linear_combination (x ^ 2 + (a : ZMod (c ^ 2)) * b) * hx
        rw [this]
        exact ha.mul hb
      have hxu : IsUnit x := (isUnit_pow_iff (by norm_num)).mp hx4
      obtain ⟨xi, hxi⟩ := isUnit_iff_exists_inv.mp hxu
      refine ⟨((a : ZMod (c ^ 2)) + b) * xi, ?_⟩
      linear_combination xi ^ 2 * hs - 2 * xi ^ 2 * hx + 2 * (x * xi + 1) * hxi
    · rintro ⟨y, hy⟩
      have hyu : IsUnit y := by
        have : IsUnit (y ^ 2) := by rw [hy]; exact h2
        exact (isUnit_pow_iff (by norm_num)).mp this
      obtain ⟨yi, hyi⟩ := isUnit_iff_exists_inv.mp hyu
      refine ⟨((a : ZMod (c ^ 2)) + b) * yi, ?_⟩
      linear_combination yi ^ 2 * hs - (a : ZMod (c ^ 2)) * b * yi ^ 2 * hy
        + (a : ZMod (c ^ 2)) * b * (y * yi + 1) * hyi
