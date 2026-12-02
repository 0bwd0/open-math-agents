import OMAStatements.S_arxiv_2207_00802
import Mathlib

namespace OMA.W289

open Polynomial

theorem coeff_zero_of_deg {K : Type} [Field K] (q : K[X]) (m N : ℕ) (hq : q.degree ≤ m)
    (h : m < N) : q.coeff N = 0 := by
  apply coeff_eq_zero_of_degree_lt
  exact lt_of_le_of_lt hq (by exact_mod_cast h)

theorem claim {K : Type} [Field K] (S : Submodule K K[X]) (hS : ∀ p ∈ S, p.divX ∈ S) :
    ∀ m : ℕ, ∀ p ∈ S, p.degree ≤ m → p.coeff m ≠ 0 → ∀ q : K[X], q.degree ≤ m → q ∈ S := by
  intro m
  induction m with
  | zero =>
    intro p hp hpd hpc q hq
    have hp' : p = C (p.coeff 0) := eq_C_of_degree_le_zero (by exact_mod_cast hpd)
    have hq' : q = C (q.coeff 0) := eq_C_of_degree_le_zero (by exact_mod_cast hq)
    have : q = (q.coeff 0 / p.coeff 0) • p := by
      rw [hq', hp', smul_C, coeff_C_zero, coeff_C_zero, smul_eq_mul, div_mul_cancel₀ _ hpc]
    rw [this]
    exact S.smul_mem _ hp
  | succ m ih =>
    intro p hp hpd hpc q hq
    have hd : p.divX.degree ≤ m := by
      rw [degree_le_iff_coeff_zero]
      intro N hN
      rw [coeff_divX]
      apply coeff_zero_of_deg p (m+1) (N+1) (by exact_mod_cast hpd)
      have : (m : WithBot ℕ) < N := hN
      have : m < N := by exact_mod_cast this
      omega
    have hc : p.divX.coeff m ≠ 0 := by rw [coeff_divX]; exact hpc
    set c := q.coeff (m+1) / p.coeff (m+1) with hcdef
    have hq2 : (q - c • p).degree ≤ m := by
      rw [degree_le_iff_coeff_zero]
      intro N hN
      have : (m : WithBot ℕ) < N := hN
      have hmN : m < N := by exact_mod_cast this
      rw [coeff_sub, coeff_smul, smul_eq_mul]
      rcases Nat.lt_or_ge (m+1) N with h | h
      · rw [coeff_zero_of_deg q (m+1) N (by exact_mod_cast hq) h,
          coeff_zero_of_deg p (m+1) N (by exact_mod_cast hpd) h]
        simp
      · have : N = m + 1 := by omega
        subst this
        rw [hcdef, div_mul_cancel₀ _ hpc, sub_self]
    have h1 := ih p.divX (hS p hp) hd hc (q - c • p) hq2
    have : q = (q - c • p) + c • p := by abel
    rw [this]
    exact S.add_mem h1 (S.smul_mem _ hp)

end OMA.W289

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_00802.main := by
  intro K _ n S hSn hS
  have hex : ∃ ℓ, S ≤ degreeLT K ℓ := ⟨n, hSn⟩
  classical
  have inj : ∀ a b : ℕ, degreeLT K a = degreeLT K b → a = b := by
    have key : ∀ a b : ℕ, a < b → degreeLT K a ≠ degreeLT K b := by
      intro a b hab h
      have h1 : (X ^ a : K[X]) ∈ degreeLT K b := by
        rw [mem_degreeLT, degree_X_pow]; exact_mod_cast hab
      rw [← h, mem_degreeLT, degree_X_pow] at h1
      exact lt_irrefl _ h1
    intro a b h
    rcases lt_trichotomy a b with h' | h' | h'
    · exact absurd h (key a b h')
    · exact h'
    · exact absurd h.symm (key b a h')
  have hEq : S = degreeLT K (Nat.find hex) := by
    apply le_antisymm (Nat.find_spec hex)
    rcases hℓ : Nat.find hex with _ | m
    · intro q hq
      rw [mem_degreeLT] at hq
      have : q = 0 := by
        by_contra hne
        rw [degree_eq_natDegree hne] at hq
        exact absurd hq (by simp)
      rw [this]; exact S.zero_mem
    · have hmin : ¬ S ≤ degreeLT K m := Nat.find_min hex (by omega)
      have hspec := Nat.find_spec hex
      rw [hℓ] at hspec
      rw [SetLike.not_le_iff_exists] at hmin
      obtain ⟨p, hp, hpm⟩ := hmin
      have hp1 := hspec hp
      rw [mem_degreeLT] at hp1 hpm
      have hpd : p.degree ≤ m := by
        exact Polynomial.degree_le_of_natDegree_le (by
          by_contra hh
          rw [not_le] at hh
          have hne : p ≠ 0 := by rintro rfl; simp at hpm
          rw [degree_eq_natDegree hne] at hp1
          have : p.natDegree < m + 1 := by exact_mod_cast hp1
          omega)
      have hne : p ≠ 0 := by rintro rfl; simp at hpm
      have hpn : p.natDegree = m := by
        rw [degree_eq_natDegree hne] at hpd hpm
        have h1 : p.natDegree ≤ m := by exact_mod_cast hpd
        have h2 : ¬ p.natDegree < m := by exact_mod_cast hpm
        omega
      have hpc : p.coeff m ≠ 0 := by
        rw [← hpn]; exact mt leadingCoeff_eq_zero.mp hne
      intro q hq
      rw [mem_degreeLT] at hq
      apply OMA.W289.claim S hS m p hp hpd hpc q
      rw [degree_le_iff_coeff_zero]
      intro N hN
      apply coeff_eq_zero_of_degree_lt
      apply lt_of_lt_of_le hq
      have : (m : WithBot ℕ) < N := hN
      have : m < N := by exact_mod_cast this
      exact_mod_cast (show m + 1 ≤ N by omega)
  refine ⟨Nat.find hex, ⟨Nat.find_min' hex hSn, hEq⟩, ?_⟩
  rintro ℓ ⟨_, hℓ⟩
  exact inj _ _ (hℓ.symm.trans hEq)

