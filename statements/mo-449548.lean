import Mathlib
/-! # Some elementary geometric inequalities of spinorial origin
https://mathoverflow.net/questions/449548

Zero locus in every degree, solving for the first even point with all other points fixed.
-/
namespace OMA.S_mo_449548
structure Point where
  x : ℝ
  y : ℝ
  z : ℝ
  unit : x^2 + y^2 + z^2 = 1
abbrev Spin := ℂ × ℂ
noncomputable def xy (v : Point) : ℂ := ⟨v.x,v.y⟩
-- Independent entries of twice the Hermitian outer product.
def Lifts (s : Spin) (v : Point) : Prop :=
  2*s.1*starRingEnd ℂ s.1 = 1+(v.z : ℂ) ∧
  2*s.2*starRingEnd ℂ s.1 = xy v ∧
  2*s.2*starRingEnd ℂ s.2 = 1-(v.z : ℂ)
noncomputable def chart (v : Point) : Spin :=
  if v.z = -1 then (0,2) else (1+(v.z : ℂ), xy v)
noncomputable def ip (s t : Spin) : ℂ := starRingEnd ℂ s.1 * t.1 + starRingEnd ℂ s.2 * t.2
noncomputable def pairing {m : ℕ} (s t : Fin m → Spin) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i, ip (s (σ i)) (t i)
-- Two deletion coefficients. The products omit the free even point at index zero.
noncomputable def coeff {n : ℕ} (u : Fin (n+1) → Point) (v : Fin n → Point) (k : Spin → ℂ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin (n+1)), starRingEnd ℂ (k (chart (u (σ 0)))) *
    ∏ i : Fin n, ip (chart (u (σ i.succ))) (chart (v i))
theorem main : ∀ (n : ℕ) (u v : Fin (n+1) → Point) (s t : Fin (n+1) → Spin),
    (∀ i, Lifts (s i) (u i)) → (∀ i, Lifts (t i) (v i)) →
    let A := coeff u (fun i => v i.succ) Prod.fst
    let B := coeff u (fun i => v i.succ) Prod.snd
    ‖pairing s t‖^2 = 0 ↔
      (A = 0 ∧ B = 0) ∨ (B = 0 ∧ (v 0).z = -1) ∨
      (B ≠ 0 ∧ (v 0).z ≠ -1 ∧ xy (v 0) / (1+((v 0).z : ℂ)) = -A/B) := by sorry
end OMA.S_mo_449548
