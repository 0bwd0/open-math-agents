import OMAStatements.S_arxiv_2610_11760
import Mathlib

namespace OMA.S_arxiv_2610_11760

private theorem w_main :
    ∀ (m : ℕ), 2 ≤ m → ∀ (A B : Fin m → ℝ) (MA MB δ : ℝ), 0 < MA → 0 < MB →
      (∀ ℓ, |A ℓ| ≤ MA) → (∀ ℓ, |B ℓ| ≤ MB) → |δ| ≤ 1 →
      (∏ ℓ, (A ℓ + δ * B ℓ) =
          ∏ ℓ, A ℓ + δ * ∑ r, B r * ∏ ℓ ∈ Finset.univ.erase r, A ℓ + remainder m A B δ) ∧
        |remainder m A B δ| ≤
          δ ^ 2 * ∑ k ∈ Finset.Icc 2 m, (m.choose k : ℝ) * MB ^ k * MA ^ (m - k) := by
  intro m hm A B MA MB δ hMA hMB hA hB hδ
  constructor
  · have hprod : ∏ ℓ : Fin m, (A ℓ + δ * B ℓ) =
        ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          δ ^ S.card * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ := by
      calc ∏ ℓ : Fin m, (A ℓ + δ * B ℓ)
          = ∏ ℓ ∈ (Finset.univ : Finset (Fin m)), (δ * B ℓ + A ℓ) := by
            refine Finset.prod_congr rfl fun ℓ _ => add_comm _ _
        _ = ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
              (∏ j ∈ S, δ * B j) * (∏ ℓ ∈ Finset.univ \ S, A ℓ) := by
            rw [Finset.prod_add]
        _ = ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
              δ ^ S.card * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.compl_eq_univ_sdiff]
    have hfib : ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
          δ ^ S.card * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ =
        ∑ k ∈ Finset.Icc 0 m, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          δ ^ k * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 0 m)]
      · refine Finset.sum_congr rfl fun k _ => ?_
        have hflt : (Finset.univ : Finset (Fin m)).powerset.filter (fun S => S.card = k) =
            (Finset.univ : Finset (Fin m)).powersetCard k := by
          ext S
          simp [Finset.mem_powersetCard]
        rw [hflt]
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [(Finset.mem_powersetCard.mp hS).2]
      · intro S _
        simp only [Finset.mem_Icc, zero_le, true_and]
        calc S.card ≤ Fintype.card (Fin m) := Finset.card_le_univ S
          _ = m := Fintype.card_fin m
    have hIcc : Finset.Icc 0 m = insert 0 (insert 1 (Finset.Icc 2 m)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hprod, hfib, hIcc]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have h0 : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 0,
        δ ^ 0 * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ = ∏ ℓ, A ℓ := by
      simp
    have h1 : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 1,
        δ ^ 1 * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ =
        δ * ∑ r, B r * ∏ ℓ ∈ Finset.univ.erase r, A ℓ := by
      rw [Finset.powersetCard_one, Finset.sum_map, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Function.Embedding.coeFn_mk]
      have hc : ({r} : Finset (Fin m))ᶜ = Finset.univ.erase r := by
        ext x
        simp
      rw [hc, pow_one, Finset.prod_singleton, mul_assoc]
    have h2 : ∑ k ∈ Finset.Icc 2 m, ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        δ ^ k * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ = remainder m A B δ := by
      rw [remainder, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow : δ ^ k = δ ^ 2 * δ ^ (k - 2) := by
        rw [← pow_add, Nat.add_sub_cancel' hk2]
      rw [hpow]
      ring
    rw [h0, h1, h2]
    ring
  · rw [remainder, abs_mul, abs_of_nonneg (sq_nonneg δ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun k hk => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        |δ ^ (k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ| ≤ MB ^ k * MA ^ (m - k) := by
      intro S hS
      have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
      have hSccard : Sᶜ.card = m - k := by
        rw [Finset.card_compl, Fintype.card_fin, hScard]
      rw [abs_mul, abs_mul, abs_pow, Finset.abs_prod, Finset.abs_prod]
      have hδp : |δ| ^ (k - 2) ≤ 1 := pow_le_one₀ (abs_nonneg δ) hδ
      have hBp : ∏ j ∈ S, |B j| ≤ MB ^ k := by
        calc ∏ j ∈ S, |B j| ≤ ∏ _j ∈ S, MB :=
              Finset.prod_le_prod (fun j _ => abs_nonneg _) (fun j _ => hB j)
          _ = MB ^ k := by rw [Finset.prod_const, hScard]
      have hAp : ∏ ℓ ∈ Sᶜ, |A ℓ| ≤ MA ^ (m - k) := by
        calc ∏ ℓ ∈ Sᶜ, |A ℓ| ≤ ∏ _ℓ ∈ Sᶜ, MA :=
              Finset.prod_le_prod (fun ℓ _ => abs_nonneg _) (fun ℓ _ => hA ℓ)
          _ = MA ^ (m - k) := by rw [Finset.prod_const, hSccard]
      have h1 : |δ| ^ (k - 2) * (∏ j ∈ S, |B j|) ≤ 1 * MB ^ k :=
        mul_le_mul hδp hBp (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
      have h2 : |δ| ^ (k - 2) * (∏ j ∈ S, |B j|) * (∏ ℓ ∈ Sᶜ, |A ℓ|) ≤
          (1 * MB ^ k) * MA ^ (m - k) :=
        mul_le_mul h1 hAp (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
      linarith
    calc ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          |δ ^ (k - 2) * (∏ j ∈ S, B j) * ∏ ℓ ∈ Sᶜ, A ℓ|
        ≤ ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, (MB ^ k * MA ^ (m - k)) :=
          Finset.sum_le_sum hterm
      _ = (m.choose k : ℝ) * MB ^ k * MA ^ (m - k) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, mul_assoc]

end OMA.S_arxiv_2610_11760

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_11760.main := OMA.S_arxiv_2610_11760.w_main
