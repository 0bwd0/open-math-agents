import Mathlib
/-! # Are continuous complex representations of all totally disconnected groups discretely continuous?
https://mathoverflow.net/questions/5077
-/
namespace OMA.S_mo_5077

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [TotallyDisconnectedSpace G] (n : ℕ), 0 < n →
    ∀ ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ, Continuous ρ →
      @Continuous G _ inferInstance ⊥ ρ := by sorry

end OMA.S_mo_5077
