import OMAStatements.S_mo_357900
import Mathlib

open OMA.S_mo_357900

theorem OMA.solution : type_of% @OMA.S_mo_357900.main := by
  intro E G _ _ _ _ π hs hc hsimple hn _ _ g hg t ht
  have ht2 : t ^ 2 ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_pow, ht, ← hg, pow_orderOf_eq_one]
  refine ⟨ht2, ?_⟩
  intro y hy
  have hd : y * t⁻¹ ∈ π.ker := by simp [MonoidHom.mem_ker, hy, ht]
  refine ⟨hd, ?_⟩
  let c : π.ker := ⟨t ^ 2, ht2⟩
  let d : π.ker := ⟨y * t⁻¹, hd⟩
  let w := d ^ 2 * c
  have comm : Commute (d : E) t := (Subgroup.mem_center_iff.mp (hc hd) t).symm
  have hw : (w : E) = y ^ 2 := by
    change (y * t⁻¹) ^ 2 * t ^ 2 = y ^ 2
    rw [← comm.mul_pow]
    simp [d]
  have heven : 2 ∣ orderOf y := by simpa [hy, hg] using orderOf_map_dvd π y
  have horder : orderOf y = 2 * orderOf w := by
    rw [← Subgroup.orderOf_coe w, hw, orderOf_pow y, Nat.gcd_eq_right heven]
    omega
  let S := (Finset.Icc 1 (Fintype.card π.ker)).filter (fun n => w ^ n = 1)
  have hmem : orderOf w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨orderOf_pos w, orderOf_le_card_univ⟩, pow_orderOf_eq_one w⟩
  have hS : S.Nonempty := ⟨_, hmem⟩
  have hmin : S.min' hS = orderOf w := by
    apply (Finset.min'_eq_iff ..).2
    refine ⟨hmem, ?_⟩
    intro n hn
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hn
    exact Nat.le_of_dvd (Finset.mem_Icc.mp hi).1 (orderOf_dvd_of_pow_eq_one he)
  change orderOf y = if h : S.Nonempty then 2 * S.min' h else 0
  rw [dif_pos hS, hmin, horder]
