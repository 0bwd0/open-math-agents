import Mathlib

/-! # Morphisms of spectral sequences and alternating products
https://mathoverflow.net/questions/117472

Use the one-row case: each term is a rational line, and `d n` is the
boundary from degree `n+1` to degree `n`. Scalar chain maps induce the
same scalar on cycles modulo boundaries. Even the full sequence of
component maps does not determine the alternating homology determinant.
-/
namespace OMA.S_mo_117472
abbrev EndQ := ℚ →ₗ[ℚ] ℚ

def out (d : ℕ → EndQ) : ℕ → EndQ
  | 0 => 0
  | n+1 => d n

def ComplexLaw (d : ℕ → EndQ) : Prop :=
  ∀ n, LinearMap.range (d n) ≤ LinearMap.ker (out d n)

abbrev cycles (d : ℕ → EndQ) (n : ℕ) := LinearMap.ker (out d n)
abbrev boundaries (d : ℕ → EndQ) (n : ℕ) :=
  (LinearMap.range (d n)).comap (cycles d n).subtype
abbrev Homology (d : ℕ → EndQ) (n : ℕ) :=
  (cycles d n) ⧸ boundaries d n

noncomputable def hdet (d : ℕ → EndQ) (c : ℚ) (n : ℕ) : ℚ :=
  LinearMap.det (c • (LinearMap.id : Homology d n →ₗ[ℚ] Homology d n))

theorem main : ¬ ∃ rule : (ℕ → EndQ) → ℚ,
    ∀ (d : ℕ → EndQ) (c : ℚ), ComplexLaw d → c ≠ 0 →
    ∀ N : ℕ, (∀ n ≥ N, Module.finrank ℚ (Homology d n) = 0) →
      rule (fun _ => c • LinearMap.id) =
        ∏ n ∈ Finset.range N, (if Even n then hdet d c n else (hdet d c n)⁻¹) := by sorry
end OMA.S_mo_117472
