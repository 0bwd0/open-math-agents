import OMAStatements.S_mo_293474
import Mathlib

open Finset OMA.S_mo_293474 in
theorem OMA.h_push_add {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H)
    (l r : G → ℝ) (h : H) :
    push F (fun g => l g + r g) h = push F l h + push F r h := by
  unfold push; exact Finset.sum_add_distrib

open Finset OMA.S_mo_293474 in
theorem OMA.h_obs_le {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H)
    (r : G → ℝ) :
    observed F r ≤ Real.sqrt ((Fintype.card G : ℝ) * energy F r) := by
  have key : ∀ h, |push F r h| = Real.sqrt ((fiber F h).card : ℝ) *
      (|push F r h| / Real.sqrt ((fiber F h).card : ℝ)) := by
    intro h
    by_cases hc : (fiber F h).card = 0
    · have : fiber F h = ∅ := Finset.card_eq_zero.mp hc
      simp [push, this]
    · have : 0 < Real.sqrt ((fiber F h).card : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc))
      field_simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun h => Real.sqrt ((fiber F h).card : ℝ))
    (fun h => |push F r h| / Real.sqrt ((fiber F h).card : ℝ))
  have e1 : ∑ h, Real.sqrt ((fiber F h).card : ℝ) ^ 2 = Fintype.card G := by
    simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [← Nat.cast_sum]
    congr 1
    unfold fiber
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_coe.mpr (Finset.mem_univ (F x)))]
    rfl
  have e2 : ∑ h, (|push F r h| / Real.sqrt ((fiber F h).card : ℝ)) ^ 2 = energy F r := by
    unfold energy
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _)]
  have ho : observed F r = ∑ h, Real.sqrt ((fiber F h).card : ℝ) *
      (|push F r h| / Real.sqrt ((fiber F h).card : ℝ)) := by
    unfold observed; exact Finset.sum_congr rfl (fun h _ => key h)
  rw [ho]
  apply Real.le_sqrt_of_sq_le
  rw [← e1, ← e2]
  exact hcs

open Finset OMA.S_mo_293474 in
theorem OMA.h_energy_le {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H)
    (r : G → ℝ) : energy F r ≤ ∑ g, r g ^ 2 := by
  unfold energy
  rw [← Finset.sum_fiberwise univ F (fun g => r g ^ 2)]
  apply Finset.sum_le_sum
  intro h _
  have := sq_sum_le_card_mul_sum_sq (s := fiber F h) (f := r)
  unfold fiber at this
  unfold push fiber
  by_cases hc : (univ.filter (fun g => F g = h)).card = 0
  · rw [hc, Nat.cast_zero, div_zero]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)), mul_comm]
    exact this

open Finset OMA.S_mo_293474 in
theorem OMA.h_gram {G H : Type*} [Fintype G] [Fintype H] [DecidableEq H] (F : G → H)
    (r : G → ℝ) {I : Type*} [Fintype I] (a : I → ℝ) (φ : I → G → ℝ)
    (hr : ∀ g, r g = ∑ i, a i * φ i g) :
    energy F r = ∑ i, ∑ j, a i * a j * gram F φ i j := by
  have hp : ∀ h, push F r h = ∑ i, a i * push F (φ i) h := by
    intro h; unfold push; simp_rw [hr, Finset.mul_sum]; exact Finset.sum_comm
  unfold energy gram
  simp_rw [hp, sq, Finset.sum_mul_sum, Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun h _ => ?_)
  ring

open Finset OMA.S_mo_293474 in
theorem OMA.solution : type_of% @OMA.S_mo_293474.main := by
  intro G H _ _ _ _ _ Q F c k _ _ _ _ l d r
  refine ⟨?_, OMA.h_energy_le F r, fun I _ a φ hr => OMA.h_gram F r a φ hr⟩
  have hd : d = fun g => l g + r g := by funext g; simp only [r]; ring
  calc observed F d = ∑ h, |push F l h + push F r h| := by
        unfold observed; refine Finset.sum_congr rfl (fun h _ => ?_); rw [hd, OMA.h_push_add]
    _ ≤ observed F l + observed F r := by
        unfold observed; rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun h _ => abs_add_le _ _)
    _ ≤ _ := by gcongr; exact OMA.h_obs_le F r
