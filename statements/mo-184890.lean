import Mathlib

/-! # Orthonormal bases for Sobolev spaces
https://mathoverflow.net/questions/184890

Use mean-value / highest-derivative coordinates. Levels are numbered downwards:
level zero is the top derivative, level `m` the function. Each integration
constant is fixed by prescribing the mean of the new level on the unit interval.
The finite Hilbert sum over components includes the scalar case at n = 1.
-/
namespace OMA.S_mo_184890
open MeasureTheory Set
noncomputable def μ : Measure ℝ := volume.restrict (Ioc 0 1)
instance : IsFiniteMeasure μ := by unfold μ; infer_instance
abbrev Scalar (m : ℕ) := WithLp 2 (EuclideanSpace ℝ (Fin m) × Lp ℝ 2 μ)
abbrev W (m n : ℕ) := PiLp 2 (fun _ : Fin n => Scalar m)
noncomputable def prim (g : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, g t ∂μ
noncomputable def level {m : ℕ} (v : Scalar m) : ℕ → ℝ → ℝ
  | 0 => v.ofLp.2
  | k+1 => fun x => prim (level v k) x + (if h : k < m then v.ofLp.1 ⟨k,h⟩ else 0) - ∫ t, prim (level v k) t ∂μ
/-- FTC characterization of the componentwise Sobolev jet on the interval. -/
def Jet (m n : ℕ) (u : Fin n → ℕ → ℝ → ℝ) : Prop :=
  ∀ j, MemLp (u j 0) 2 μ ∧ ∀ k < m, ∀ x ∈ Icc (0:ℝ) 1,
    u j (k+1) x = u j (k+1) 0 + prim (u j k) x

theorem main : ∀ m n : ℕ, 0 < m → 0 < n →
    (∀ v : W m n, Jet m n (fun j => level (v j)) ∧
      ∀ j (k : Fin m), (∫ x, level (v j) (k.val+1) x ∂μ) = (v j).ofLp.1 k) ∧
    (∀ u, Jet m n u → ∃ v : W m n, ∀ j, u j 0 =ᵐ[μ] level (v j) 0 ∧
      ∀ k < m, EqOn (u j (k+1)) (level (v j) (k+1)) (Icc 0 1)) ∧
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (W m n)), ∀ v : W m n,
      HasSum (fun i => (inner ℝ (b i) v)^2) (‖v‖^2) := by sorry
end OMA.S_mo_184890
