import OMAReductions.R_mo_144208_R1_H4_R1
import Mathlib

-- Reduction mo-144208.R1.H4.R1.H1.R1 of step mo-144208.R1.H4.R1.H1
-- Credit: @vikrant1998

namespace OMA.R_mo_144208_R1_H4_R1_H1_R1

open Finset
open OMA.R_mo_144208_R1_H4_R1

lemma endpoint_residue (i m a : ℕ) :
    (2 : ℤ) ^ (i + 3) ∣ ((2 : ℤ) ^ (i + 3) * m + 1) ^ a - 1 := by
  have h := shift_dvd ((2 : ℤ) ^ (i + 3) * m) 1 a
  rw [one_pow, add_comm 1] at h
  exact (dvd_mul_right _ _).trans h

lemma sum_residue (i m a : ℕ) (ha : 2 ≤ a) :
    (2 : ℤ) ^ (i + 3) ∣
      (∑ k ∈ range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ a) -
        (if Even a then (m : ℤ) * 2 ^ (i + 2) else 0) := by
  rcases Nat.even_or_odd a with he | ho
  · simpa [he, show i + 1 + 2 = i + 3 by omega, show i + 1 + 1 = i + 2 by omega]
      using YE (i + 1) a m he (by omega)
  · have hne : ¬ Even a := by
      obtain ⟨j, hj⟩ := ho
      rintro ⟨k, hk⟩
      omega
    rw [if_neg hne, sub_zero]
    exact (pow_dvd_pow 2 (by omega)).trans (F3 i a m ho (by
      obtain ⟨k, hk⟩ := ho
      omega))

lemma power_residue (i b : ℕ) (z : ℤ) (hz : (2 : ℤ) ^ (i + 2) ∣ z - 1) :
    (2 : ℤ) ^ (i + 3) ∣ (z ^ b - 1) - (z - 1) * b := by
  have h := sq_dvd_add_pow_sub_sub (z - 1) 1 b
  have h' : (2 : ℤ) ^ (i + 3) ∣ (z - 1)^2 := by
    have hh := mul_dvd_mul hz hz
    rw [← pow_add, ← sq] at hh
    exact (pow_dvd_pow 2 (by omega)).trans hh
  apply dvd_of_eq _ _ _ (h'.trans h)
  simp
  ring

lemma parity_obstruction (a b c i m : ℕ) (hm : Odd m) (ha : 0 < a) (hc : 2 ≤ c)
    (h : (∑ k ∈ Icc 1 (2 ^ (i + 3) * m + 1), k ^ a) ^ b =
      ∑ k ∈ Icc 1 (2 ^ (i + 3) * m + 1), k ^ c) :
    (Even b → Odd c) ∧ (Odd b → 2 ≤ a → (Even a ↔ Even c)) := by
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ ha, icc_eq_P _ _ (by omega),
    P_succ a (2 ^ (i + 3) * m + 1), P_succ c (2 ^ (i + 3) * m + 1)] at hZ
  have hn : ((2 ^ (i + 3) * m + 1 : ℕ) : ℤ) = (2 : ℤ) ^ (i + 3) * m + 1 := by
    push_cast
    ring
  rw [hn] at hZ
  let X : ℤ := ∑ k ∈ range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ a
  let Y : ℤ := ∑ k ∈ range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ c
  let A : ℤ := ((2 : ℤ) ^ (i + 3) * m + 1) ^ a
  let C : ℤ := ((2 : ℤ) ^ (i + 3) * m + 1) ^ c
  change (X + A) ^ b = Y + C at hZ
  have hA : (2 : ℤ) ^ (i + 3) ∣ A - 1 := endpoint_residue i m a
  have hC : (2 : ℤ) ^ (i + 3) ∣ C - 1 := endpoint_residue i m c
  have hX : (2 : ℤ) ^ (i + 2) ∣ X := F1 i a m ha
  have hZ0 : (2 : ℤ) ^ (i + 2) ∣ X + A - 1 := by
    have hh := dvd_add hX ((pow_dvd_pow 2 (by omega)).trans hA)
    simpa [add_sub_assoc] using hh
  have hP := power_residue i b (X + A) hZ0
  rw [hZ] at hP
  have hCombined : (2 : ℤ) ^ (i + 3) ∣ Y - X * b := by
    have hh := dvd_sub hP (dvd_sub hC (dvd_mul_of_dvd_left hA (b : ℤ)))
    exact dvd_of_eq _ _ _ hh (by ring)
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  have hUnit : ¬ (2 : ℤ) ^ (i + 3) ∣ (m : ℤ) * 2 ^ (i + 2) :=
    not_dvd_of (i + 2) _ _ hmz (by simp)
  constructor
  · intro hb
    rcases Nat.even_or_odd c with he | ho
    · exfalso
      obtain ⟨k, hk⟩ := hb
      have hx : (2 : ℤ) ^ (i + 3) ∣ X * (b : ℤ) := by
        obtain ⟨r, hr⟩ := hX
        refine ⟨r * k, ?_⟩
        rw [hk, hr]
        push_cast
        ring
      have hy : (2 : ℤ) ^ (i + 3) ∣ Y := by
        have hh := dvd_add hCombined hx
        exact dvd_of_eq _ _ _ hh (by ring)
      have hh := sum_residue i m c hc
      rw [if_pos he] at hh
      exact hUnit (dvd_of_eq _ _ _ (dvd_sub hy hh) (by ring))
    · exact ho
  · intro hb ha2
    obtain ⟨k, hk⟩ := hb
    have hx : (2 : ℤ) ^ (i + 3) ∣ X * ((b : ℤ) - 1) := by
      obtain ⟨r, hr⟩ := hX
      refine ⟨r * k, ?_⟩
      rw [hk, hr]
      push_cast
      ring
    have heq : (2 : ℤ) ^ (i + 3) ∣ Y - X :=
      dvd_of_eq _ _ _ (dvd_add hCombined hx) (by ring)
    have hu : (2 : ℤ) ^ (i + 3) ∣
        (if Even c then (m : ℤ) * 2 ^ (i + 2) else 0) -
        (if Even a then (m : ℤ) * 2 ^ (i + 2) else 0) :=
      dvd_of_eq _ _ _ (dvd_add (dvd_sub heq (sum_residue i m c hc))
        (sum_residue i m a ha2)) (by ring)
    by_cases hae : Even a <;> by_cases hce : Even c
    · simp [hae, hce]
    · exfalso
      exact hUnit (by simpa [hae, hce] using hu)
    · exfalso
      exact hUnit (by simpa [hae, hce] using hu)
    · simp [hae, hce]

/-- Odd (b) with the surviving parity restriction. -/
def H1 : Prop := ∀ a b c n : ℕ, 0 < a → 4 ≤ b → Odd b →
  (2 ≤ a → (Even a ↔ Even c)) →
  a * b < c → c + 2 ≤ a * b + b → n % 8 = 1 → 5 ≤ n →
  (∑ k ∈ Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c

/-- Even (b) and odd (c), with four not dividing b. -/
def H2 : Prop := ∀ a b c n : ℕ, 0 < a → 4 ≤ b → Even b → ¬ 4 ∣ b →
  (a = 1 ∨ Even a) → Odd c →
  a * b < c → c + 2 ≤ a * b + b → n % 8 = 1 → 5 ≤ n →
  (∑ k ∈ Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Icc 1 n, k ^ c

theorem main : H1 → H2 → OMA.R_mo_144208_R1_H4_R1.H1 := by
  intro h1 h2 a b c n ha hb h4 hba hc hgap hn hn5 heq
  have hab : 0 < a * b := Nat.mul_pos ha (by omega)
  have hc2 : 2 ≤ c := by omega
  obtain ⟨i, m, hm, he⟩ := decomp8 n hn5 hn
  have hp := parity_obstruction a b c i m hm ha hc2 (he ▸ heq)
  rcases Nat.even_or_odd b with hev | hod
  · exact h2 a b c n ha hb hev h4 (hba hev) (hp.1 hev) hc hgap hn hn5 heq
  · exact h1 a b c n ha hb hod (hp.2 hod) hc hgap hn hn5 heq


end OMA.R_mo_144208_R1_H4_R1_H1_R1
