import OMAStatements.S_mo_212134
import Mathlib

namespace OMA.P212134
open OMA.S_mo_212134

lemma parity_flip {m n : ℕ} {u v : Cell m n} (h : SideAdjacent u v) :
    (u.1.val + u.2.val) % 2 ≠ (v.1.val + v.2.val) % 2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : u.1.val = v.1.val := congrArg Fin.val h1
    omega
  · have : u.2.val = v.2.val := congrArg Fin.val h1
    omega

lemma even_support {m n : ℕ} (σ : Equiv.Perm (Cell m n)) (hσ : Admissible σ) :
    Even σ.support.card := by
  classical
  set S0 := σ.support.filter (fun v => (v.1.val + v.2.val) % 2 = 0) with hS0
  set S1 := σ.support.filter (fun v => ¬ (v.1.val + v.2.val) % 2 = 0) with hS1
  have hflip : ∀ v ∈ σ.support, (((σ v).1.val + (σ v).2.val) % 2 = 0 ↔
      ¬ (v.1.val + v.2.val) % 2 = 0) := by
    intro v hv
    have hne : σ v ≠ v := Equiv.Perm.mem_support.mp hv
    have hadj : SideAdjacent (σ v) v := (hσ v).resolve_left hne
    have := parity_flip hadj
    omega
  have h01 : S0.card ≤ S1.card := by
    apply Finset.card_le_card_of_injOn σ
    · intro v hv
      simp only [hS0, hS1, Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨Equiv.Perm.apply_mem_support.mpr hv.1, (hflip v hv.1).not.mpr (by simpa using hv.2)⟩
    · intro a _ b _ h; exact σ.injective h
  have h10 : S1.card ≤ S0.card := by
    apply Finset.card_le_card_of_injOn σ
    · intro v hv
      simp only [hS0, hS1, Finset.coe_filter, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨Equiv.Perm.apply_mem_support.mpr hv.1, (hflip v hv.1).mpr hv.2⟩
    · intro a _ b _ h; exact σ.injective h
  have hsum := Finset.card_filter_add_card_filter_not (s := σ.support)
    (fun v : Cell m n => (v.1.val + v.2.val) % 2 = 0)
  rw [← hS0, ← hS1] at hsum
  exact ⟨S0.card, by omega⟩

lemma sign_adm {m n : ℕ} (σ : Equiv.Perm (Cell m n)) (hσ : Admissible σ) :
    Equiv.Perm.sign σ = (-1) ^ σ.cycleFactorsFinset.card := by
  classical
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]
  have hc : Multiset.card σ.cycleType = σ.cycleFactorsFinset.card := by
    rw [Equiv.Perm.cycleType_def]; simp
  rw [hc, pow_add]
  obtain ⟨k, hk⟩ := even_support σ hσ
  rw [hk, ← two_mul, pow_mul]
  simp

end OMA.P212134

theorem OMA.solution : type_of% @OMA.S_mo_212134.main := by
  classical
  intro m n p _ _ hp
  have : Fact p.Prime := ⟨hp⟩
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hdet : (OMA.S_mo_212134.moveMatrix m n p).det = (OMA.S_mo_212134.coloredTilingCount m n p : ZMod p) := by
    rw [Matrix.det_apply]
    unfold OMA.S_mo_212134.coloredTilingCount
    push_cast
    apply Finset.sum_congr rfl
    intro σ _
    have hprod : ∏ i, OMA.S_mo_212134.moveMatrix m n p (σ i) i =
        if OMA.S_mo_212134.Admissible σ then 1 else 0 := by
      unfold OMA.S_mo_212134.moveMatrix OMA.S_mo_212134.Admissible
      rw [Finset.prod_boole]
      simp
    rw [hprod]
    split_ifs with h
    · rw [OMA.P212134.sign_adm σ h]
      have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
        rw [Nat.cast_sub hp.one_le]; simp
      rw [hp1]
      simp [Units.smul_def]
    · simp
  rw [hdet, Ne, ZMod.natCast_eq_zero_iff]

