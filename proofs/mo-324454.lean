import OMAStatements.S_mo_324454
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324454.main := by
  intro X op one hLD h1 hx1
  refine ⟨?_, ?_⟩
  · intro x p hp0 hps n
    induction n with
    | zero => rw [hps 0, hp0]
    | succ k ih => rw [hps (k + 1), ih, hLD, ← hps k, ← ih]
  · intro hperm hne hassoc
    have hz : ∀ x z : X, op x z = z := by
      intro x z
      have h := hassoc x one z
      rw [hx1, h1] at h
      exact h.symm
    have hall : ∀ a : X, a = one := by
      intro a
      obtain ⟨m, hm⟩ := hperm a a (fun _ => a) rfl rfl (fun n => (hz a a).symm)
      exact hm
    obtain ⟨a, b, hab⟩ := hne
    exact hab ((hall a).trans (hall b).symm)

