import OMAStatements.S_mo_462317
import Mathlib

open OMA.S_mo_462317

theorem OMA.solution : type_of% @OMA.S_mo_462317.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    constructor
    · intro h
      have hd : (↑(a.gcd b) : ℤ) ∣ (↑(1 : ℕ) : ℤ) :=
        h _ (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
      exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd)
    · intro h d ha hb
      have hd := Int.dvd_coe_gcd ha hb
      simpa [h, Entails] using hd
  · intro a b c
    constructor
    · intro h
      obtain ⟨x, y, hx, hy, e⟩ := exists_dvd_and_dvd_of_dvd_mul h
      exact ⟨x, y, e, hx, hy⟩
    · rintro ⟨x, y, rfl, hx, hy⟩
      exact mul_dvd_mul hx hy
  · intro a b c h hi
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    have hu : x ∣ 1 := hi x (dvd_mul_right x y) hx
    simpa [Entails] using mul_dvd_mul hu hy
