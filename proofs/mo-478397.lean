import OMAStatements.S_mo_478397
import Mathlib

namespace OMA.S_mo_478397

private noncomputable def p1 : MvPolynomial (Option (Fin 0)) ℤ := MvPolynomial.C 2

private noncomputable def p2 : MvPolynomial (Option (Fin 0)) ℤ :=
  MvPolynomial.X none ^ 2 + MvPolynomial.X none + 1

private noncomputable def P0 : Finset (MvPolynomial (Option (Fin 0)) ℤ) := {p1, p2}

private lemma polyFun_p1 {R : Type*} [CommRing R] (a : Fin 0 → R) (b : R) :
    polyFun p1 a b = (2 : R) := by
  simp [polyFun, p1]

private lemma polyFun_p2 {R : Type*} [CommRing R] (a : Fin 0 → R) (b : R) :
    polyFun p2 a b = b ^ 2 + b + 1 := by
  simp [polyFun, p2]

private lemma hasIFP_P0_zmod (n : ℕ) (hn : 0 < n) : HasIFP P0 (ZMod n) := by
  intro a b₁ hb₁ b₂ hb₂
  have h2 : (2 : ZMod n) = 0 := by
    have := hb₁ p1 (by simp [P0])
    rwa [polyFun_p1] at this
  have hdvd : n ∣ 2 := by
    have h2' : ((2 : ℕ) : ZMod n) = 0 := by simpa using h2
    exact (ZMod.natCast_eq_zero_iff 2 n).mp h2'
  have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hcases : n = 1 ∨ n = 2 := by omega
  rcases hcases with rfl | rfl
  · exact Subsingleton.elim b₁ b₂
  · exfalso
    have h := hb₁ p2 (by simp [P0])
    rw [polyFun_p2] at h
    fin_cases b₁ <;> revert h <;> decide

private lemma not_hasIFP_P0_gf4 [Fact (Nat.Prime 2)] :
    ¬ HasIFP P0 (GaloisField 2 2) := by
  classical
  letI : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  intro hIFP
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    have := GaloisField.card 2 2 (by norm_num)
    simpa using this
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    rw [Finset.card_univ, hcard]
    exact lt_of_le_of_lt Finset.card_le_two (by norm_num)
  obtain ⟨b, -, hbnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hb0 : b ≠ 0 := by
    intro h0; exact hbnot (by simp [h0])
  have hb1 : b ≠ 1 := by
    intro h1; exact hbnot (by simp [h1])
  have h2 : (2 : GaloisField 2 2) = 0 := by
    simpa using CharP.cast_eq_zero (GaloisField 2 2) 2
  have hucard : Fintype.card (GaloisField 2 2)ˣ = 3 := by
    rw [Fintype.card_units, hcard]
  have hb3 : b ^ 3 = 1 := by
    let u : (GaloisField 2 2)ˣ := Units.mk0 b hb0
    have hu : u ^ Fintype.card (GaloisField 2 2)ˣ = 1 := pow_card_eq_one
    rw [hucard] at hu
    have := congrArg (fun x : (GaloisField 2 2)ˣ => (x : GaloisField 2 2)) hu
    simpa [u] using this
  have hpoly : b ^ 2 + b + 1 = 0 := by
    have hfac : (b - 1) * (b ^ 2 + b + 1) = 0 := by
      calc (b - 1) * (b ^ 2 + b + 1) = b ^ 3 - 1 := by ring
      _ = 1 - 1 := by rw [hb3]
      _ = 0 := sub_self 1
    rcases mul_eq_zero.mp hfac with h | h
    · exact absurd (sub_eq_zero.mp h) hb1
    · exact h
  have hpoly' : (b + 1) ^ 2 + (b + 1) + 1 = 0 := by
    calc (b + 1) ^ 2 + (b + 1) + 1 = (b ^ 2 + b + 1) + 2 * (b + 1) := by ring
    _ = 0 + 0 * (b + 1) := by rw [hpoly, h2]
    _ = 0 := by ring
  have hmem1 : ∀ p ∈ P0, polyFun p Fin.elim0 b = 0 := by
    intro p hp
    simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [polyFun_p1]; exact h2
    · rw [polyFun_p2]; exact hpoly
  have hmem2 : ∀ p ∈ P0, polyFun p Fin.elim0 (b + 1) = 0 := by
    intro p hp
    simp only [P0, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [polyFun_p1]; exact h2
    · rw [polyFun_p2]; exact hpoly'
  have heq : b = b + 1 := hIFP Fin.elim0 hmem1 hmem2
  have h10 : (1 : GaloisField 2 2) = 0 := by linear_combination -heq
  exact one_ne_zero h10

end OMA.S_mo_478397

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_478397.main) := by
  intro H
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact OMA.S_mo_478397.not_hasIFP_P0_gf4
    (H 0 OMA.S_mo_478397.P0 OMA.S_mo_478397.hasIFP_P0_zmod 2 2 (by norm_num))
