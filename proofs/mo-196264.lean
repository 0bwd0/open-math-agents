import OMAStatements.S_mo_196264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_196264.main := by
  intro P G F _ _ hF _ _ _ d hd
  have diag (y : F) : d y y = 1 := (hd y y 1).2 (one_smul G y)
  have move (y z : F) : d y z • y = z := (hd y z _).1 rfl
  constructor
  · exact ⟨1, rfl, fun σ y => by simp [diag]⟩
  · obtain ⟨x⟩ := hF
    have ind (σ : P) (y : F) : d y (σ • y) = d x (σ • x) := by
      apply (hd _ _ _).2
      calc
        d x (σ • x) • y = d x (σ • x) • (d x y • x) := by rw [move x y]
        _ = d x y • (d x (σ • x) • x) := smul_comm _ _ _
        _ = d x y • (σ • x) := by rw [move]
        _ = σ • (d x y • x) := (smul_comm σ (d x y) x).symm
        _ = σ • y := by rw [move]
    refine ⟨{ toFun := fun σ => d x (σ • x), map_one' := by simp [diag], map_mul' := ?_ }, fun σ y => (ind σ y).symm⟩
    intro σ τ
    apply (hd _ _ _).2
    rw [mul_smul, move, ← ind σ (τ • x), move, mul_smul]
