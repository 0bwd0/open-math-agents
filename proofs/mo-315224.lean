import OMAStatements.S_mo_315224
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315224.main := by
  intro H C _ _
  have cancel (c : C) (hc : ∀ h : H, h +ᵥ c = c) : Subsingleton H := by
    constructor
    intro a b
    calc
      a = (a +ᵥ c) -ᵥ c := by simp
      _ = (b +ᵥ c) -ᵥ c := by rw [hc a, hc b]
      _ = b := by simp
  have uniqueC (s : Subsingleton H) : Subsingleton C := by
    constructor
    intro x y
    calc
      x = (x -ᵥ y) +ᵥ y := by simp
      _ = (0 : H) +ᵥ y := by rw [s.elim (x -ᵥ y) 0]
      _ = y := by simp
  constructor
  · constructor
    · rintro ⟨c, hc⟩
      exact cancel c hc
    · intro s
      exact ⟨Classical.arbitrary C, fun _ => (uniqueC s).elim _ _⟩
  · constructor
    · rintro ⟨c, hc⟩
      apply cancel c
      intro a
      let e : C ≃ C := { toFun := (a +ᵥ ·), invFun := (-a +ᵥ ·), left_inv := by intro x; simp [← add_vadd], right_inv := by intro x; simp [← add_vadd] }
      apply hc e
      intro h x
      change a +ᵥ (h +ᵥ x) = h +ᵥ (a +ᵥ x)
      rw [← add_vadd, ← add_vadd, add_comm a h]
    · intro s
      exact ⟨Classical.arbitrary C, fun _ _ => (uniqueC s).elim _ _⟩
