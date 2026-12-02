import OMAStatements.S_oeis_a234316
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a234316.main := by
  intro hg n hn
  obtain ⟨p, q, hp, hq, hpq⟩ := hg n hn
  rw [OMA.S_oeis_a234316.row, Finset.length_sort, ge_iff_le, Nat.one_le_iff_ne_zero,
    Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  rcases le_total q p with h | h
  · refine ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hp, ?_⟩⟩
    rwa [show 2 * n - p = q by omega]
  · refine ⟨q, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hq, ?_⟩⟩
    rwa [show 2 * n - q = p by omega]
