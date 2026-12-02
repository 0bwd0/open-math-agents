import OMAStatements.S_mo_324454

theorem OMA.solution : type_of% @OMA.S_mo_324454.main := by
  intro X op one hdist hleft hright
  constructor
  · intro x p h₀ hstep n
    induction n with
    | zero => rw [hstep, h₀]
    | succ n ih =>
      calc
        p (n + 1 + 1) = op x (op (p n) (p n)) := (hstep (n + 1)).trans (congrArg (op x) ih)
        _ = op (p (n + 1)) (p (n + 1)) := by rw [hdist, ← hstep]
  · rintro h ⟨a, b, hab⟩ hassoc
    have hall (x : X) : x = one := by
      let t : ℕ → X := Nat.twoStepInduction x x (fun _ y z => op z y)
      have hstep (n : ℕ) : t (n + 2) = op (t (n + 1)) (t n) := rfl
      have hcomm (n : ℕ) : op x (t n) = op (t n) x := by
        induction n using Nat.twoStepInduction with
        | zero => rfl
        | one => rfl
        | more n h₁ h₂ =>
          rw [hstep, ← hassoc, h₂, hassoc, h₁, ← hassoc]
      obtain ⟨n, hn⟩ := h x x t rfl rfl hstep
      exact ((hright x).symm.trans ((by rw [← hn]; exact hcomm n) :
        op x one = op one x)).trans (hleft x) |>.symm
    exact hab ((hall a).trans (hall b).symm)
