import OMAStatements.S_mo_206427
import Mathlib

namespace OMA.S_mo_206427_sol
open OMA.S_mo_206427

theorem nd_sub_int (x : ℝ) (m : ℤ) : nd (x - m) = nd x := by
  unfold nd
  rw [round_sub_intCast]
  congr 1
  push_cast
  ring

end OMA.S_mo_206427_sol

open OMA.S_mo_206427 OMA.S_mo_206427_sol in
theorem OMA.solution : type_of% @OMA.S_mo_206427.main := by
  intro k hk
  constructor
  · intro h V hV
    set c := (k + 1).factorial with hc
    have cpos : 0 < c := Nat.factorial_pos _
    have hinj : Function.Injective (fun v : ℕ => v * c) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_right cpos hab
    have hW : Speeds k (V.image (fun v : ℕ => v * c)) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj]; exact hV.1
      · intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        exact Nat.mul_pos (hV.2 v hv) cpos
    have hne : V.Nonempty := by
      rw [← Finset.card_pos, hV.1]; exact hk
    obtain ⟨v0, hv0⟩ := hne
    have hdiv : ∀ r ∈ Finset.Icc 2 (k + 1), ∃ w ∈ V.image (fun v : ℕ => v * c), r ∣ w := by
      intro r hr
      refine ⟨v0 * c, Finset.mem_image_of_mem _ hv0, ?_⟩
      apply Dvd.dvd.mul_left
      rw [Finset.mem_Icc] at hr
      exact Nat.dvd_factorial (by omega) hr.2
    obtain ⟨t, ht, htw⟩ := h _ hW hdiv
    refine ⟨Int.fract (t * c), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    intro v hv
    have := htw (v * c) (Finset.mem_image_of_mem _ hv)
    have e : Int.fract (t * c) * v = t * ((v * c : ℕ) : ℝ) - ((⌊t * c⌋ * v : ℤ) : ℝ) := by
      rw [Int.fract]; push_cast; ring
    rw [e, nd_sub_int]
    exact this
  · intro h V hV _
    exact h V hV
