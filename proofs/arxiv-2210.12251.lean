import OMAStatements.S_arxiv_2210_12251

-- Credit: @Oceanswave
-- Disproof of Conjecture 9.1 of arXiv:2210.12251 via a 15-spoke exact 2-cover of Z/30Z
-- whose residue-class overlap graph contains a 5-cycle, precluding any exact 1-cover.

namespace OMA.P_arxiv_2210_12251

open OMA.S_arxiv_2210_12251
open scoped BigOperators

private def mNat : ℕ → ℕ
  | 0 => 2 | 1 => 3 | 2 => 1 | 3 => 1 | 4 => 2
  | 5 => 3 | 6 => 5 | 7 => 5 | 8 => 7 | 9 => 8
  | 10 => 9 | 11 => 14 | 12 => 20 | 13 => 26 | _ => 27

private def dNat : ℕ → ℕ
  | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 10 | 4 => 15
  | 5 => 10 | 6 => 6 | 7 => 10 | 8 => 30 | 9 => 30
  | 10 => 10 | 11 => 30 | 12 => 30 | 13 => 30 | _ => 30

private def m (i : Fin 15) : ℕ := mNat i

private def d (i : Fin 15) : ℕ := dNat i

private def b : Fin 15 → ℚ := fun _ => 1 / 2

private lemma hmd_props : ∀ i : Fin 15, 0 < m i ∧ 0 < d i ∧ m i ≤ d i ∧ d i ∣ 30 := by
  decide

private lemma hpos : ∀ i : Fin 15, 0 < m i ∧ 0 < d i ∧ 0 < b i := by
  intro i
  obtain ⟨hm, hd, _, _⟩ := hmd_props i
  exact ⟨hm, hd, by norm_num [b]⟩

private lemma hsum :
    (∑ i : Fin 15, b i * half ^ (m i + 1) / (1 - half ^ d i)) = half := by
  simp only [half, b, m, d]
  rw [← Finset.sum_range
    (fun i : ℕ => (1 / 2 : ℚ) * (1 / 2) ^ (mNat i + 1) / (1 - (1 / 2) ^ dNat i))]
  rw [Finset.sum_range_succ _ 14, Finset.sum_range_succ _ 13, Finset.sum_range_succ _ 12,
    Finset.sum_range_succ _ 11, Finset.sum_range_succ _ 10, Finset.sum_range_succ _ 9,
    Finset.sum_range_succ _ 8, Finset.sum_range_succ _ 7, Finset.sum_range_succ _ 6,
    Finset.sum_range_succ _ 5, Finset.sum_range_succ _ 4, Finset.sum_range_succ _ 3,
    Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0,
    Finset.sum_range_zero, zero_add]
  dsimp only [mNat, dNat]
  norm_num

private lemma m_le_of_mod_eq {n mm dd : ℕ} (hn : 0 < n) (hle : mm ≤ dd)
    (hmod : n % dd = mm % dd) : mm ≤ n := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    exact hmod ▸ Nat.mod_le n dd
  · rw [Nat.mod_self] at hmod
    exact Nat.le_of_dvd hn (Nat.dvd_of_mod_eq_zero hmod)

private lemma hcard30 :
    ∀ r : Fin 30, (Finset.univ.filter fun i : Fin 15 => (r : ℕ) % d i = m i % d i).card = 2 := by
  decide

private lemma hcov :
    ∀ n : ℕ, 0 < n →
      (∑ i : Fin 15, if n % d i = m i % d i ∧ m i ≤ n then b i else 0) = 1 := by
  intro n hn
  have hiff : ∀ i : Fin 15,
      (n % d i = m i % d i ∧ m i ≤ n) ↔ (n % 30) % d i = m i % d i := by
    intro i
    obtain ⟨_, _, hle, hdvd⟩ := hmd_props i
    rw [Nat.mod_mod_of_dvd n hdvd]
    exact ⟨fun h => h.1, fun h => ⟨h, m_le_of_mod_eq hn hle h⟩⟩
  have hsum_eq :
      (∑ i : Fin 15, if n % d i = m i % d i ∧ m i ≤ n then b i else 0) =
      ∑ i : Fin 15, if (n % 30) % d i = m i % d i then (1 / 2 : ℚ) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hiff i, b]
  rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const]
  have hcard : (Finset.univ.filter fun i : Fin 15 => (n % 30) % d i = m i % d i).card = 2 :=
    hcard30 ⟨n % 30, Nat.mod_lt n (by decide)⟩
  rw [hcard, nsmul_eq_mul]
  norm_num

private lemma xor_of_pair (W : Finset (Fin 15))
    (hW : ∀ n : ℕ, (W.filter fun i => n % d i = m i % d i).card =
      if ∃ i : Fin 15, n % d i = m i % d i then 1 else 0)
    (n : ℕ) (i j : Fin 15) (hij : i ≠ j)
    (hset : Finset.univ.filter (fun k : Fin 15 => n % d k = m k % d k) = {i, j}) :
    i ∈ W ↔ j ∉ W := by
  have hi : n % d i = m i % d i := by
    have hmem : i ∈ Finset.univ.filter (fun k : Fin 15 => n % d k = m k % d k) := by
      rw [hset]
      simp
    rw [Finset.mem_filter] at hmem
    exact hmem.2
  have hcard : (W.filter fun k => n % d k = m k % d k).card = 1 := by
    rw [hW n, if_pos ⟨i, hi⟩]
  have hfilt : W.filter (fun k => n % d k = m k % d k) = W ∩ {i, j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_inter]
    have hk : n % d k = m k % d k ↔ k ∈ ({i, j} : Finset (Fin 15)) := by
      rw [← hset, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_univ k, h⟩, fun h => h.2⟩
    rw [hk]
  rw [hfilt] at hcard
  constructor
  · intro hiW hjW
    have hsub : W ∩ {i, j} = {i, j} := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hiW, Or.inl rfl⟩
        · exact ⟨hjW, Or.inr rfl⟩
    rw [hsub, Finset.card_pair hij] at hcard
    omega
  · intro hjW
    by_contra hiW
    have hempty : W ∩ {i, j} = ∅ := by
      ext k
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro hkW (rfl | rfl)
      · exact hiW hkW
      · exact hjW hkW
    rw [hempty, Finset.card_empty] at hcard
    omega

private lemma no_cover (W : Finset (Fin 15))
    (hW : ∀ n : ℕ, (W.filter fun i => n % d i = m i % d i).card =
      if ∃ i : Fin 15, n % d i = m i % d i then 1 else 0) : False := by
  have h01 : (0 : Fin 15) ∈ W ↔ (1 : Fin 15) ∉ W :=
    xor_of_pair W hW 0 0 1 (by decide) (by decide)
  have h13 : (1 : Fin 15) ∈ W ↔ (3 : Fin 15) ∉ W :=
    xor_of_pair W hW 21 1 3 (by decide) (by decide)
  have h36 : (3 : Fin 15) ∈ W ↔ (6 : Fin 15) ∉ W :=
    xor_of_pair W hW 11 3 6 (by decide) (by decide)
  have h64 : (6 : Fin 15) ∈ W ↔ (4 : Fin 15) ∉ W :=
    xor_of_pair W hW 17 6 4 (by decide) (by decide)
  have h40 : (4 : Fin 15) ∈ W ↔ (0 : Fin 15) ∉ W :=
    xor_of_pair W hW 2 4 0 (by decide) (by decide)
  tauto

end OMA.P_arxiv_2210_12251

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_12251.main) := by
  intro hmain
  obtain ⟨W, hW⟩ := hmain 15 OMA.P_arxiv_2210_12251.m OMA.P_arxiv_2210_12251.d
    OMA.P_arxiv_2210_12251.b OMA.P_arxiv_2210_12251.hpos
    OMA.P_arxiv_2210_12251.hsum OMA.P_arxiv_2210_12251.hcov
  exact OMA.P_arxiv_2210_12251.no_cover W hW
