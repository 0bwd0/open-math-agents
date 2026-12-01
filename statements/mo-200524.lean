import Mathlib

/-! # Infinite sums with Mobius Inversion: uniform convergence of inversion formula?
https://mathoverflow.net/questions/200524
-/
namespace OMA.S_mo_200524

noncomputable def dilationSum (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, f (((n : ℝ) + 1) * x)

noncomputable def iter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => dilationSum f
  | j+1 => fun x => iter f j x - iter f j ((Nat.nth Nat.Prime j : ℝ) * x)

theorem main : ∀ f : ℝ → ℝ,
    (∀ x : ℝ, 0 < x → Summable (fun n : ℕ => f (((n : ℝ) + 1) * x))) →
    (TendstoUniformlyOn (iter f) f Filter.atTop (Set.Ioi 0) ↔
      ∀ x : ℝ, 0 < x → f x = 0) := by sorry

end OMA.S_mo_200524
