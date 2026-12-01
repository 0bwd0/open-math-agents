import OMAStatements.S_mo_18124
import Mathlib

open OMA.S_mo_18124

theorem OMA.solution : type_of% @OMA.S_mo_18124.main := by
  intro n inst σ horth
  constructor
  · rintro ⟨f, ⟨_, hid, hc, hi⟩, hcy, hr⟩
    have shift (x : ZMod n) (k : ℕ) : f k (x + k) = σ x + k := by
      induction k with
      | zero => simpa [hr]
      | succ k ih => rw [Nat.cast_succ, ← add_assoc, hcy, ih, add_assoc]
    refine ⟨hr ▸ hid 0, ?_, ?_⟩
    · intro x
      simpa [hr] using hi 0 x
    · intro x
      have h := shift (-x) x.val
      simp only [ZMod.natCast_zmod_val, neg_add_cancel] at h
      rw [hc x 0, hr] at h
      exact eq_sub_of_add_eq h.symm
  · rintro ⟨hz, hi, hc⟩
    let f : ZMod n → ZMod n → ZMod n := fun i j => i + σ (j - i)
    have hinv (i : ZMod n) : Function.Involutive (f i) := by
      intro j
      simp [f, hi]
    refine ⟨f, ⟨fun i => (hinv i).bijective, ?_, ?_, hinv⟩, ?_, ?_⟩
    · intro i
      simp [f, hz]
    · intro i j
      dsimp [f]
      rw [show i - j = -(j - i) by ring, hc]
      ring
    · intro i j
      dsimp [f]
      rw [show j + 1 - (i + 1) = j - i by ring]
      ring
    · funext j
      simp [f]
