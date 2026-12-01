import OMAStatements.S_mo_204519
import Mathlib

open OMA.S_mo_204519

private lemma sign_zmod2_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  change x i + x i = 0
  rcases zmod2_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide

private lemma sum_sign_submodule_nonneg {n : ℕ}
    (W : Submodule (ZMod 2) (Fin n → ZMod 2)) [DecidablePred (· ∈ W)] (y : Fin n → ZMod 2) :
    0 ≤ ∑ γ ∈ Finset.univ.filter (fun γ => γ ∈ W), (-1 : ℤ) ^ (dotProduct y γ).val := by
  set Wfin := Finset.univ.filter (fun γ : Fin n → ZMod 2 => γ ∈ W)
  by_cases h : ∀ γ ∈ W, dotProduct y γ = 0
  · have hsum :
        ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val = ∑ _γ ∈ Wfin, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro γ hγ
      have hγW : γ ∈ W := (Finset.mem_filter.mp hγ).2
      simp [h γ hγW]
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_nonneg _
  · push Not at h
    rcases h with ⟨γ₀, hγ₀W, hdot⟩
    have hdot1 : dotProduct y γ₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hdot
    have hneg :
        ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val =
          -(∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val) := by
      have hbij :
          ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val =
            ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y (γ + γ₀)).val := by
        refine Finset.sum_bij (fun γ _ => γ + γ₀) ?_ ?_ ?_ ?_
        · intro γ hγ
          simp only [Wfin, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
          exact W.add_mem hγ hγ₀W
        · intro γ₁ _ γ₂ _ heq
          simpa [add_assoc, zmod2_add_self] using congrArg (· + γ₀) heq
        · intro γ hγ
          refine ⟨γ + γ₀, ?_, ?_⟩
          · simp only [Wfin, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
            exact W.add_mem hγ hγ₀W
          · simp [add_assoc, zmod2_add_self]
        · intro γ _
          simp [add_assoc, zmod2_add_self]
      conv_lhs => rw [hbij]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro γ _
      rw [dotProduct_add, sign_zmod2_add, hdot1]
      have hv : (1 : ZMod 2).val = 1 := rfl
      rw [hv]
      ring
    linarith

private def orthMap {n : ℕ} (T : Finset (Fin n → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (T → ZMod 2) where
  toFun γ x := dotProduct x.1 γ
  map_add' γ₁ γ₂ := by
    ext x
    exact dotProduct_add x.1 γ₁ γ₂
  map_smul' c γ := by
    ext x
    simp [dotProduct_smul]

private lemma card_orth_ge {n : ℕ} (T : Finset (Fin n → ZMod 2))
    [DecidablePred (· ∈ LinearMap.ker (orthMap T))] :
    2 ^ (n - T.card) ≤
      (Finset.univ.filter (fun γ : Fin n → ZMod 2 => γ ∈ LinearMap.ker (orthMap T))).card := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (orthMap T)
  have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by
    simp
  have hcod : Module.finrank (ZMod 2) (T → ZMod 2) = T.card := by
    simp
  have hrange : Module.finrank (ZMod 2) (LinearMap.range (orthMap T)) ≤ T.card := by
    rw [← hcod]
    exact Submodule.finrank_le _
  have hker : n - T.card ≤ Module.finrank (ZMod 2) (LinearMap.ker (orthMap T)) := by
    omega
  have hcardW :
      Fintype.card (LinearMap.ker (orthMap T)) =
        2 ^ Module.finrank (ZMod 2) (LinearMap.ker (orthMap T)) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker (orthMap T))]
    simp [ZMod.card]
  have hfilt :
      (Finset.univ.filter (fun γ : Fin n → ZMod 2 => γ ∈ LinearMap.ker (orthMap T))).card =
        Fintype.card (LinearMap.ker (orthMap T)) := by
    rw [Fintype.card_subtype]
  rw [hfilt, hcardW]
  exact Nat.pow_le_pow_right (by norm_num) hker

theorem OMA.solution : type_of% @OMA.S_mo_204519.main := by
  classical
  intro n t m f hf hsum hm1 hmn hmt ht
  -- Support of f
  set S : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x => f x = 1)
  have hf_ind : ∀ x, f x = if x ∈ S then 1 else 0 := by
    intro x
    rcases hf x with h0 | h1
    · have hx : x ∉ S := by simp [S, h0]
      simp [hx, h0]
    · have hx : x ∈ S := by simp [S, h1]
      simp [hx, h1]
  have hScard : S.card = t := by
    have h1 : (∑ x : Fin n → ZMod 2, f x) = (S.card : ℤ) := by
      have : (∑ x : Fin n → ZMod 2, f x) = ∑ x : Fin n → ZMod 2, if x ∈ S then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl (fun x _ => hf_ind x)
      rw [this, Finset.sum_boole]
      simp
    omega
  have hWH : ∀ γ, walshHadamard f γ = ∑ x ∈ S, (-1 : ℤ) ^ (dotProduct x γ).val := by
    intro γ
    unfold walshHadamard
    have :
        (∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (dotProduct x γ).val * f x) =
          ∑ x : Fin n → ZMod 2, if x ∈ S then (-1 : ℤ) ^ (dotProduct x γ).val else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hf_ind x]
      split_ifs <;> ring
    rw [this, Finset.sum_ite_mem, Finset.univ_inter]
  -- Translate S so that 0 ∈ S'
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rcases hSne with ⟨x₀, hx₀S⟩
  set S' : Finset (Fin n → ZMod 2) := S.image (fun x => x + x₀)
  have hS'card : S'.card = t := by
    rw [Finset.card_image_of_injective S (fun a b h => by simpa [add_assoc, zmod2_add_self] using congrArg (· + x₀) h)]
    exact hScard
  have h0S' : (0 : Fin n → ZMod 2) ∈ S' := by
    refine Finset.mem_image.mpr ⟨x₀, hx₀S, zmod2_add_self x₀⟩
  have habs_eq :
      ∀ γ, |walshHadamard f γ| = |∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val| := by
    intro γ
    rw [hWH γ]
    have hsum_img :
        ∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val =
          (-1 : ℤ) ^ (dotProduct x₀ γ).val * ∑ x ∈ S, (-1 : ℤ) ^ (dotProduct x γ).val := by
      rw [Finset.sum_image (fun a _ b _ h => by simpa [add_assoc, zmod2_add_self] using congrArg (· + x₀) h)]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [add_dotProduct, sign_zmod2_add, mul_comm]
    rw [hsum_img, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  -- Pick subset T ⊆ S'.erase 0 of size m - 1, and S₀ = insert 0 T of size m
  have hcard_erase : m - 1 ≤ (S'.erase 0).card := by
    rw [Finset.card_erase_of_mem h0S', hS'card]
    omega
  rcases Finset.exists_subset_card_eq hcard_erase with ⟨T, hTsub, hTcard⟩
  have h0T : (0 : Fin n → ZMod 2) ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
  set S₀ : Finset (Fin n → ZMod 2) := insert 0 T
  have hS₀sub : S₀ ⊆ S' := Finset.insert_subset h0S' (hTsub.trans (Finset.erase_subset 0 S'))
  have hS₀card : S₀.card = m := by
    rw [Finset.card_insert_of_notMem h0T, hTcard]
    omega
  -- Orthogonal subspace W = ker (orthMap T)
  set W := LinearMap.ker (orthMap T)
  set Wfin : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun γ : Fin n → ZMod 2 => γ ∈ W)
  have hWcard : 2 ^ (n - m + 1) ≤ Wfin.card := by
    have h1 := card_orth_ge T
    have h2 : n - T.card = n - m + 1 := by omega
    rwa [h2] at h1
  have h0W : (0 : Fin n → ZMod 2) ∈ Wfin := by
    simp [Wfin, W]
  -- Double counting sum over Wfin
  have hdouble :
      (m : ℤ) * (Wfin.card : ℤ) ≤
        ∑ γ ∈ Wfin, ∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val := by
    rw [Finset.sum_comm]
    have hle1 :
        ∑ y ∈ S₀, ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val ≤
          ∑ y ∈ S', ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hS₀sub
      intro y _ _
      exact sum_sign_submodule_nonneg W y
    have heqS₀ :
        ∑ y ∈ S₀, ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val = (m : ℤ) * (Wfin.card : ℤ) := by
      have hterm :
          ∀ y ∈ S₀, ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val = (Wfin.card : ℤ) := by
        intro y hy
        have hdot0 : ∀ γ ∈ Wfin, dotProduct y γ = 0 := by
          intro γ hγ
          have hγW : γ ∈ W := (Finset.mem_filter.mp hγ).2
          rcases Finset.mem_insert.mp hy with rfl | hyT
          · simp
          · have := congrFun (LinearMap.mem_ker.mp hγW) ⟨y, hyT⟩
            simpa [orthMap] using this
        have :
            ∑ γ ∈ Wfin, (-1 : ℤ) ^ (dotProduct y γ).val = ∑ _γ ∈ Wfin, (1 : ℤ) :=
          Finset.sum_congr rfl (fun γ hγ => by simp [hdot0 γ hγ])
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hS₀card]
    linarith
  -- Split out γ = 0
  have hsplit :
      ∑ γ ∈ Wfin, ∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val =
        (t : ℤ) + ∑ γ ∈ Wfin.erase 0, ∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val := by
    rw [← Finset.add_sum_erase _ _ h0W]
    have h0term : ∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y 0).val = (t : ℤ) := by
      simp [hS'card]
    rw [h0term]
  -- Pigeonhole on Wfin.erase 0
  by_contra hcontra
  push Not at hcontra
  have hupper :
      ∑ γ ∈ Wfin.erase 0, ∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val ≤
        ((Wfin.card : ℤ) - 1) * ((m : ℤ) - 1) := by
    have hle :
        ∀ γ ∈ Wfin.erase 0, ∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val ≤ (m : ℤ) - 1 := by
      intro γ hγ
      have hγne : γ ≠ 0 := (Finset.mem_erase.mp hγ).1
      have hlt := hcontra γ hγne
      rw [habs_eq γ] at hlt
      have habs := le_abs_self (∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val)
      linarith
    calc
      ∑ γ ∈ Wfin.erase 0, ∑ y ∈ S', (-1 : ℤ) ^ (dotProduct y γ).val
          ≤ ∑ _γ ∈ Wfin.erase 0, ((m : ℤ) - 1) := Finset.sum_le_sum hle
      _ = ((Wfin.erase 0).card : ℤ) * ((m : ℤ) - 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((Wfin.card : ℤ) - 1) * ((m : ℤ) - 1) := by
          have h1 : 1 ≤ Wfin.card := Finset.card_pos.mpr ⟨0, h0W⟩
          rw [Finset.card_erase_of_mem h0W, Nat.cast_sub h1, Nat.cast_one]
  have hWfin_gt : (t : ℤ) + 1 < (Wfin.card : ℤ) + (m : ℤ) := by
    have : t + 1 < Wfin.card + m := by omega
    exact_mod_cast this
  nlinarith
