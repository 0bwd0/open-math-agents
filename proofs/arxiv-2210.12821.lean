import OMAStatements.S_arxiv_2210_12821
import Mathlib

namespace OMA.P_arxiv_2210_12821

theorem roots_of_disc (K : Type) [Field K] (h3 : (3 : K) ≠ 0) (β : K)
    (h : 1 + 4 * β ^ 3 = 0) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0} = {-β, 2 * β} ∧ -β ≠ 2 * β := by
  refine ⟨?_, ?_⟩
  · ext t
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro ht
      have hf : (t + β) * (t - 2 * β) ^ 2 = 0 := by linear_combination ht + h
      rcases mul_eq_zero.mp hf with h1 | h1
      · left; linear_combination h1
      · right; have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
        linear_combination this
    · rintro (rfl | rfl)
      · linear_combination -h
      · linear_combination -h
  · intro he
    have h0 : 3 * β = 0 := by linear_combination -he
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact h3 h1
    · rw [h1] at h; norm_num at h

theorem two_roots_disc (K : Type) [Field K] (h3 : (3 : K) ≠ 0) (β : K)
    (hS : {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2) : 1 + 4 * β ^ 3 = 0 := by
  obtain ⟨r1, r2, hne, hSe⟩ := Set.ncard_eq_two.mp hS
  have hmem : ∀ t : K, t ^ 3 - 3 * β * t ^ 2 - 1 = 0 ↔ t = r1 ∨ t = r2 := by
    intro t
    have := congrArg (fun s : Set K => t ∈ s) hSe
    simpa using this
  have h1 : r1 ^ 3 - 3 * β * r1 ^ 2 - 1 = 0 := (hmem r1).mpr (Or.inl rfl)
  have h2 : r2 ^ 3 - 3 * β * r2 ^ 2 - 1 = 0 := (hmem r2).mpr (Or.inr rfl)
  have ha : r1 * r2 + r1 * (3 * β - r1 - r2) + r2 * (3 * β - r1 - r2) = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination (-1 : K) * h1 + h2
  have h3r : (3 * β - r1 - r2) ^ 3 - 3 * β * (3 * β - r1 - r2) ^ 2 - 1 = 0 := by
    linear_combination h1 - ((3 * β - r1 - r2) - r1) * ha
  have hprod : r1 * r2 * (3 * β - r1 - r2) = 1 := by
    linear_combination h1 + r1 * ha
  rcases (hmem _).mp h3r with hc | hc
  · have hr1 : r1 ≠ 0 := by
      intro hz; rw [hz] at hprod; simp at hprod
    have hrel : r1 + 2 * r2 = 0 := by
      apply mul_left_cancel₀ hr1
      linear_combination ha - (r1 + r2) * hc
    have hb3 : 3 * (β + r2) = 0 := by linear_combination hc + 2 * hrel
    have hb : β + r2 = 0 := (mul_eq_zero.mp hb3).resolve_left h3
    have e1 : r1 = -2 * r2 := by linear_combination hrel
    have e2 : β = -r2 := by linear_combination hb
    subst e1 e2
    linear_combination -hprod
  · have hr2 : r2 ≠ 0 := by
      intro hz; rw [hz] at hprod; simp at hprod
    have hrel : r2 + 2 * r1 = 0 := by
      apply mul_left_cancel₀ hr2
      linear_combination ha - (r1 + r2) * hc
    have hb3 : 3 * (β + r1) = 0 := by linear_combination hc + 2 * hrel
    have hb : β + r1 = 0 := (mul_eq_zero.mp hb3).resolve_left h3
    have e1 : r2 = -2 * r1 := by linear_combination hrel
    have e2 : β = -r1 := by linear_combination hb
    subst e1 e2
    linear_combination -hprod

theorem mem_iff (K : Type) [Field K] (h3 : (3 : K) ≠ 0) (β : K) :
    {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2 ↔ 1 + 4 * β ^ 3 = 0 := by
  constructor
  · exact two_roots_disc K h3 β
  · intro h
    obtain ⟨he, hne⟩ := roots_of_disc K h3 β h
    rw [he]
    exact Set.ncard_pair hne

theorem three_ne (K : Type) [Field K] [Fintype K]
    (hm : Fintype.card K % 3 = 1 ∨ Fintype.card K % 3 = 2) : (3 : K) ≠ 0 := by
  intro h3
  have hk := Nat.div_add_mod (Fintype.card K) 3
  have hc := FiniteField.cast_card_eq_zero K
  rcases hm with hm | hm
  · rw [hm] at hk
    have := congrArg (Nat.cast : ℕ → K) hk
    push_cast at this
    rw [hc, h3] at this
    have h1 : (1 : K) = 0 := by linear_combination this
    exact one_ne_zero h1
  · rw [hm] at hk
    have := congrArg (Nat.cast : ℕ → K) hk
    push_cast at this
    rw [hc, h3] at this
    have h1 : (1 : K) = 0 := by linear_combination h3 - this
    exact one_ne_zero h1

theorem pow_six (K : Type) [Field K] [Fintype K] (k : ℕ)
    (hq : Fintype.card K = 3 * k + 2) (x : K) : x ^ (6 * k + 3) = x := by
  have hp := FiniteField.pow_card x
  rw [hq] at hp
  calc x ^ (6 * k + 3) = x ^ (3 * k + 2) * x ^ (3 * k + 1) := by
        rw [← pow_add]; congr 1; ring
    _ = x * x ^ (3 * k + 1) := by rw [hp]
    _ = x ^ (3 * k + 2) := by ring
    _ = x := hp

theorem part1 (K : Type) [Field K] [Fintype K] (h2 : (2 : K) ≠ 0)
    (hm : Fintype.card K % 3 = 2) :
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 1 := by
  have h3 : (3 : K) ≠ 0 := three_ne K (Or.inr hm)
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hq : Fintype.card K = 3 * (Fintype.card K / 3) + 2 := by
    have := Nat.div_add_mod (Fintype.card K) 3
    omega
  set k := Fintype.card K / 3
  apply Set.ncard_eq_one.mpr
  refine ⟨(-(1 / 4 : K)) ^ (2 * k + 1), ?_⟩
  ext β
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [mem_iff K h3 β]
  constructor
  · intro h
    have hb : β ^ 3 = -(1 / 4) := by
      apply mul_left_cancel₀ h4
      rw [mul_neg, mul_one_div_cancel h4]
      linear_combination h
    rw [← hb, ← pow_mul]
    have : 3 * (2 * k + 1) = 6 * k + 3 := by ring
    rw [this, pow_six K k hq β]
  · intro h
    have hb : β ^ 3 = -(1 / 4) := by
      rw [h, ← pow_mul]
      have : (2 * k + 1) * 3 = 6 * k + 3 := by ring
      rw [this, pow_six K k hq]
    rw [hb, mul_neg, mul_one_div_cancel h4]
    ring

theorem part2 (K : Type) [Field K] [Fintype K] (hm : Fintype.card K % 3 = 1)
    (hnc : ¬ ∃ c : K, c ^ 3 = 2) :
    {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2}.ncard = 0 := by
  have h3 : (3 : K) ≠ 0 := three_ne K (Or.inl hm)
  have he : {β : K | {t : K | t ^ 3 - 3 * β * t ^ 2 - 1 = 0}.ncard = 2} = ∅ := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hβ
    have h := two_roots_disc K h3 β hβ
    exact hnc ⟨-2 * β, by linear_combination (-2 : K) * h⟩
  rw [he, Set.ncard_empty]

theorem solution_main : type_of% @OMA.S_arxiv_2210_12821.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ h2 hm
    exact part1 K h2 hm
  · intro K _ _ _ hm hnc
    exact part2 K hm hnc
  · intro K _ h3 β h
    exact roots_of_disc K h3 β h

end OMA.P_arxiv_2210_12821

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_12821.main :=
  OMA.P_arxiv_2210_12821.solution_main
