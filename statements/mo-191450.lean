import Mathlib
/-! # Dimension of certain polynomial spaces
https://mathoverflow.net/questions/191450

A data-dependent formula valid in every degree, using the rank of an explicit numerical matrix.
-/
namespace OMA.S_mo_191450
open Polynomial
noncomputable def Z {n : ℕ} (d : ℕ) (η ω : Fin n → ℂ) : Submodule ℂ (degreeLT ℂ (d+1)) where
  carrier := {p | ∀ i, eval (ω i) (derivative (p : ℂ[X])) = η i * eval (ω i) (p : ℂ[X])}
  zero_mem' := by simp
  add_mem' := by intro p q hp hq i; simpa [mul_add, hp i, hq i] using congrArg₂ (· + ·) (hp i) (hq i)
  smul_mem' := by intro c p hp i; simp [hp i]; ring

noncomputable def A {n : ℕ} (d : ℕ) (η ω : Fin n → ℂ) : Matrix (Fin n) (Fin (d+1)) ℂ := fun i j => (j.val : ℂ) * ω i ^ (j.val - 1) - η i * ω i ^ j.val

theorem main : ∀ (n d : ℕ) (η ω : Fin n → ℂ), Function.Injective ω → Module.finrank ℂ (Z d η ω) = d+1 - (A d η ω).rank := by sorry
end OMA.S_mo_191450
