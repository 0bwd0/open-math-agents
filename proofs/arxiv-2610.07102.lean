import OMAStatements.S_arxiv_2610_07102
import Mathlib

open OMA.S_arxiv_2610_07102

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_07102.main) := by
  intro hmain
  obtain ⟨F, hHam, hUniq, hConj⟩ := hmain 9 (by decide) (by norm_num)
  have hshift : ∀ m : ℕ, ∀ σ ∈ F, ∃ ρ ∈ F, ∀ z : ZMod 9, ρ z = σ (z - m) + m := by
    intro m
    induction m with
    | zero => exact fun σ hσ => ⟨σ, hσ, by simp⟩
    | succ m ih =>
      intro σ hσ
      obtain ⟨ρ, hρ, hρz⟩ := ih σ hσ
      exact ⟨_, hConj ρ hρ, fun z => by simp [Equiv.Perm.mul_apply, hρz]; ring_nf⟩
  obtain ⟨σ, ⟨hσF, hσ0⟩, _⟩ := hUniq 0 3 (by unfold IsArc; decide)
  obtain ⟨hcyc, hfix, harc⟩ := hHam σ hσF
  obtain ⟨x, _, y, _, hxy, hfxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.univ) (t := Finset.Icc 1 ((9 - 1) / 2)) (by decide)
    (f := fun x => (σ x - x).val) (fun a _ => harc a)
  have hd : σ x - x = σ y - y := ZMod.val_injective 9 hfxy
  obtain ⟨ρ, hρF, hρz⟩ := hshift (y - x).val σ hσF
  have hk := ZMod.natCast_zmod_val (y - x)
  have hρy : ρ y = σ y := by
    rw [hρz, hk, sub_sub_cancel]
    linear_combination hd
  have hρσ : ρ = σ := (hUniq y (ρ y) ((hHam ρ hρF).2.2 y)).unique ⟨hρF, rfl⟩ ⟨hσF, hρy.symm⟩
  have hiter : ∀ j : ℕ, σ ((j : ZMod 9) * (y - x)) = 3 + (j : ZMod 9) * (y - x) := by
    intro j
    induction j with
    | zero => simpa using hσ0
    | succ j ih =>
      have h1 := hρz ((j : ZMod 9) * (y - x) + (y - x))
      rw [hρσ, hk, add_sub_cancel_right, ih] at h1
      rw [Nat.cast_succ, add_one_mul, h1]
      ring
  have hdec : ∀ k : ZMod 9, k ≠ 0 → (∃ j : ZMod 9, j * k = 3) ∧ (∃ j : ZMod 9, j * k = 6) := by
    decide
  obtain ⟨⟨j3, hj3⟩, ⟨j6, hj6⟩⟩ := hdec (y - x) (sub_ne_zero.mpr (Ne.symm hxy))
  have h3 := hiter j3.val
  have h6 := hiter j6.val
  rw [ZMod.natCast_zmod_val, hj3] at h3
  rw [ZMod.natCast_zmod_val, hj6] at h6
  have hinv : ∀ i : ℕ, (σ ^ i) 0 = 0 ∨ (σ ^ i) 0 = 3 ∨ (σ ^ i) 0 = 6 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h | h <;> rw [h] <;> simp only [hσ0, h3, h6] <;> decide
  obtain ⟨i, hi⟩ := hcyc.exists_pow_eq (hfix 0) (hfix 1)
  revert hi
  rcases hinv i with h | h | h <;> rw [h] <;> decide
