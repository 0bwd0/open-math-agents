import OMAStatements.S_arxiv_1810_00022
import Mathlib

open scoped MatrixGroups

namespace OMA.S_arxiv_1810_00022

lemma mem_Gamma0_iff (ℓ : ℕ) (g : SL(2, ℤ)) :
    g ∈ CongruenceSubgroup.Gamma0 ℓ ↔ (ℓ : ℤ) ∣ g 1 0 := by
  rw [CongruenceSubgroup.Gamma0_mem]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) ℓ

lemma solution_aux :
    ∀ ℓ : ℕ, ℓ.Prime → ∀ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ),
      CongruenceSubgroup.Gamma0 ℓ ≤ H → H = CongruenceSubgroup.Gamma0 ℓ ∨ H = ⊤ := by
  intro ℓ hℓ H hle
  by_cases hsub : H ≤ CongruenceSubgroup.Gamma0 ℓ
  · exact Or.inl (le_antisymm hsub hle)
  · right
    rw [SetLike.not_le_iff_exists] at hsub
    obtain ⟨g, hgH, hgnot⟩ := hsub
    have hndvd : ¬ ((ℓ : ℤ) ∣ g 1 0) := by
      rwa [mem_Gamma0_iff] at hgnot
    have hcop_nat : Nat.Coprime (g 1 0).natAbs ℓ :=
      (hℓ.coprime_iff_not_dvd.mpr (fun hd => hndvd (Int.natCast_dvd.mpr hd))).symm
    have hgcd : Int.gcd (g 1 0) (ℓ : ℤ) = 1 := by
      simpa [Int.gcd] using hcop_nat
    have huv : (Int.gcdA (g 1 0) (ℓ : ℤ)) * g 1 0 + (Int.gcdB (g 1 0) (ℓ : ℤ)) * (ℓ : ℤ) = 1 := by
      have h1 := Int.gcd_eq_gcd_ab (g 1 0) (ℓ : ℤ)
      rw [hgcd, Nat.cast_one] at h1
      linarith
    set u : ℤ := Int.gcdA (g 1 0) (ℓ : ℤ)
    set v : ℤ := Int.gcdB (g 1 0) (ℓ : ℤ)
    set k : ℤ := -(g 0 0) * u
    have hT : ModularGroup.T ∈ H := by
      apply hle
      rw [mem_Gamma0_iff]
      simp [ModularGroup.T]
    have hTk : ModularGroup.T ^ k ∈ H := H.zpow_mem hT k
    set g1 : SL(2, ℤ) := ModularGroup.T ^ k * g
    have hg1H : g1 ∈ H := H.mul_mem hTk hgH
    have hg1_00 : (ℓ : ℤ) ∣ g1 0 0 := by
      have hmul : g1 0 0 = g 0 0 + k * g 1 0 := by
        change ((ModularGroup.T ^ k : SL(2, ℤ)).1 * g.1) 0 0 = g 0 0 + k * g 1 0
        rw [ModularGroup.coe_T_zpow]
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul]
      refine ⟨g 0 0 * v, ?_⟩
      have : g 0 0 * (u * g 1 0 + v * (ℓ : ℤ)) = g 0 0 * 1 := by rw [huv]
      linarith
    have hSg1 : ModularGroup.S * g1 ∈ CongruenceSubgroup.Gamma0 ℓ := by
      rw [mem_Gamma0_iff]
      have hmul : (ModularGroup.S * g1) 1 0 = g1 0 0 := by
        change ((ModularGroup.S : SL(2, ℤ)).1 * g1.1) 1 0 = g1 0 0
        simp [ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hmul]
      exact hg1_00
    have hS : ModularGroup.S ∈ H := by
      have h1 : ModularGroup.S * g1 ∈ H := hle hSg1
      have h2 : (ModularGroup.S * g1) * g1⁻¹ = ModularGroup.S := by group
      rw [← h2]
      exact H.mul_mem h1 (H.inv_mem hg1H)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    have hcl : Subgroup.closure {ModularGroup.S, ModularGroup.T} ≤ H := by
      rw [Subgroup.closure_le]
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact hS
      · exact hT
    exact hcl hx

end OMA.S_arxiv_1810_00022

theorem OMA.solution : type_of% @OMA.S_arxiv_1810_00022.main := OMA.S_arxiv_1810_00022.solution_aux
