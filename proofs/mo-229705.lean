import OMAStatements.S_mo_229705
import Mathlib
open Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_229705.main := by
  intro p hp prime h a b ha hab
  have pos (i : ℕ) : (0:ℝ) < p i := by exact_mod_cast (prime i).pos
  have unb (x : ℝ) : ∃ j : ℕ, x < (p j : ℝ) := by
    obtain ⟨j,hj⟩ := exists_nat_gt x
    exact ⟨j,hj.trans_le (by exact_mod_cast hp.id_le j)⟩
  have hr : 1 < b/a := (lt_div_iff₀ ha).2 (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hr))
  obtain ⟨m,hm⟩ := unb ((p N : ℝ)/a)
  have hbase := (div_lt_iff₀ ha).1 hm
  let P := fun i : ℕ => a * (p m : ℝ) < p i
  have hex : ∃ i, P i := unb _
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hNk : N < k := by
    by_contra! hh
    have hl : (p k : ℝ) ≤ p N := by exact_mod_cast hp.monotone hh
    dsimp [P] at hk
    linarith
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have prev : ¬ P i := Nat.find_min hex (show i < k by omega)
  change ¬ a * (p m : ℝ) < p i at prev
  have gap := (div_lt_div_iff₀ (pos i) ha).1 (hN i (by omega))
  refine ⟨k,m,(lt_div_iff₀ (pos m)).2 hk,(div_lt_iff₀ (pos m)).2 ?_⟩
  rw [hi]
  have hpos : 0 < b := ha.trans hab
  have hb := mul_le_mul_of_nonneg_left (le_of_not_gt prev) hpos.le
  nlinarith [gap, hb]
