import OMAStatements.S_oeis_a070961
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

namespace OMA.R_oeis_a070961_R1

open Filter OMA.S_oeis_a070961
open scoped Topology

/-- The maximal count is reached at every power of two. -/
def H1 : Prop := ∀ m : ℕ, a (2 ^ m) = 2 ^ m - 1

/-- The decimal interval in the conjecture for the lower limit. -/
def H2 : Prop := liminf ratio atTop ∈ Set.Ico (7 / 10 : ℝ) (8 / 10)

lemma ratio_bounds (n : ℕ) : 0 ≤ ratio n ∧ ratio n ≤ 1 := by
  unfold ratio
  constructor
  · positivity
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · apply (div_le_one (by exact_mod_cast hn)).mpr
      exact_mod_cast (show a n ≤ n by
        unfold a
        apply le_trans (Finset.card_filter_le _ _)
        simp)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a070961.main := by
  intro hpowers hlower
  refine ⟨?_, hlower⟩
  have hp : Tendsto (fun m : ℕ => (2 : ℕ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hg : Tendsto (fun m : ℕ => ((2 : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hlim : Tendsto (ratio ∘ fun m : ℕ => 2 ^ m) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub hg
    rw [sub_zero] at h
    refine h.congr fun m => ?_
    change 1 - ((2 : ℝ) ^ m)⁻¹ = (a (2 ^ m) : ℝ) / (2 ^ m : ℕ)
    rw [hpowers m, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
    push_cast
    field_simp
  apply le_antisymm
  · exact limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun n => (ratio_bounds n).1)
        (Eventually.of_forall fun n => (ratio_bounds n).2)
  · rw [← hlim.limsup_eq]
    exact hp.limsup_comp_le_limsup
      (isCoboundedUnder_le_of_le _ fun n => (ratio_bounds n).1)
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n => (ratio_bounds n).2)⟩

end OMA.R_oeis_a070961_R1
