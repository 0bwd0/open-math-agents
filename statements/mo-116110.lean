import Mathlib

/-! # Shannon capacity of all graphs of order 6
https://mathoverflow.net/questions/116110 -/
namespace OMA.S_mo_116110

def Rim (a b : Fin 5) : Prop := a + 1 = b ∨ b + 1 = a

def cycle : SimpleGraph (Fin 5) where
  Adj := Rim
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨by intro a; unfold Rim; fin_cases a <;> decide⟩

/-- The hub is `none`; the first `d` consecutive spokes are absent. -/
def wheel (d : ℕ) : SimpleGraph (Option (Fin 5)) where
  Adj
    | some a, some b => Rim a b
    | none, some b => d ≤ b.val
    | some a, none => d ≤ a.val
    | none, none => False
  symm := ⟨by intro x y; cases x <;> cases y <;> simp_all [Rim, or_comm]⟩
  loopless := ⟨by
    intro x
    cases x with
    | none => exact id
    | some a =>
      change ¬ Rim a a
      exact cycle.loopless.irrefl a⟩

/-- A zero-error code: each two distinct messages differ at a nonadjacent pair in some coordinate. -/
def Feasible {V : Type} (G : SimpleGraph V) (k m : ℕ) : Prop :=
  ∃ w : Fin m → Fin k → V, ∀ i j, i ≠ j → ∃ t, w i t ≠ w j t ∧ ¬ G.Adj (w i t) (w j t)

noncomputable def capacity {V : Type} (G : SimpleGraph V) : ℝ :=
  sSup {r | ∃ k m : ℕ, 0 < k ∧ Feasible G k m ∧ r = (m : ℝ) ^ (1 / (k : ℝ))}

theorem main : capacity cycle = Real.sqrt 5 → ∀ d : ℕ, d ≤ 2 → capacity (wheel d) = Real.sqrt 5 := by sorry
end OMA.S_mo_116110
