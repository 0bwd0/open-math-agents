import OMAStatements.S_mo_511601
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511601.main := by
  refine ⟨Option ℕ,
    fun u v => (∃ n, u = some n ∧ v = some (n+1)) ∨ (u = none ∧ v = some 2),
    fun u => match u with
      | none => 0
      | some n => n, ⟨none⟩, ?_, ?_, ?_, ?_⟩
  · intro v
    cases v with
    | none => exact ⟨some 2, Or.inr ⟨rfl, rfl⟩⟩
    | some n => exact ⟨some (n+1), Or.inl ⟨n, rfl, rfl⟩⟩
  · refine Subrelation.wf ?_ (InvImage.wf (fun u : Option ℕ => match u with
      | none => 0
      | some n => n) wellFounded_lt)
    intro u v h
    rcases h with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · show n < n + 1
      omega
    · show 0 < 2
      omega
  · intro v
    constructor
    · rintro m ⟨u, h, rfl⟩
      rcases h with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_refl _
      · show 0 + 1 ≤ 2
        omega
    · intro b hb
      cases v with
      | none => exact Nat.zero_le _
      | some k =>
        cases k with
        | zero => exact Nat.zero_le _
        | succ n =>
          exact hb ⟨some n, Or.inl ⟨n, rfl, rfl⟩, rfl⟩
  · rintro ⟨_, hV⟩
    obtain ⟨w, hE, hw, _⟩ := hV none (by decide)
    rcases hE with ⟨n, h1, _⟩ | ⟨_, rfl⟩
    · cases h1
    · exact hw (by decide)
