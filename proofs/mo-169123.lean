import OMAStatements.S_mo_169123
import Mathlib

open Finset

private theorem obstruction {k m d : ℕ} (hk : 2 ≤ k) (hm : m < 2*k) (hd : 0 < d)
    (N : Fin (2*k) → Finset (Fin m)) (hN : ∀ i, (N i).card = d)
    (he : ∀ S : Finset (Fin (2*k)), S.Nonempty → S.card ≤ k →
      (1-(1/10:ℝ))*d*S.card < ((S.biUnion N).card:ℝ)) : False := by
  classical
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2*k)))) (n := k) (by simp; omega)
  have ht := he T (card_pos.mp (by omega)) hT.le
  rw [hT] at ht
  have hb := card_le_univ (T.biUnion N)
  simp only [Fintype.card_fin] at hb
  have hb' : ((T.biUnion N).card : ℝ) < 2*(k:ℝ) := by exact_mod_cast (lt_of_le_of_lt hb hm)
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hdeg := (mul_lt_mul_iff_left₀ hk').mp (lt_trans ht hb')
  have hnon (i : Fin (2*k)) : (N i).Nonempty := card_pos.mp (by rw [hN]; exact hd)
  choose f hf using hnon
  have hn : ¬ Function.Injective f := by
    intro hi
    have hh := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin] at hh
    omega
  simp only [Function.Injective, not_forall, exists_prop] at hn
  obtain ⟨i,j,hij,hne⟩ := hn
  have hs : ({i,j} : Finset (Fin (2*k))).card = 2 := by simp [hne]
  have hex := he {i,j} (by simp) (by omega)
  rw [hs] at hex
  norm_num [biUnion_insert] at hex
  have hcap : 0 < (N i ∩ N j).card := card_pos.mpr ⟨f i, mem_inter.mpr ⟨hf i,hij ▸ hf j⟩⟩
  have hsum := card_union_add_card_inter (N i) (N j)
  rw [hN,hN] at hsum
  have hu : (N i ∪ N j).card + 1 ≤ d+d := by omega
  have hu' : ((N i ∪ N j).card : ℝ) + 1 ≤ (d:ℝ)+d := by exact_mod_cast hu
  linarith only [hex,hu',hdeg]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169123.main) := by
  rintro ⟨C,D,_,_,H⟩
  have impossible (k : ℕ) (hk : 2 ≤ k) : False := by
    obtain ⟨m,d,_,hm,hd,_,_,N,hN,he⟩ := H (2*k) k (by omega) le_rfl (1/10) (by norm_num)
    exact obstruction hk hm hd N hN he
  exact impossible 2 le_rfl
