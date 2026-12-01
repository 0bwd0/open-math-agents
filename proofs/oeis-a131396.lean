import OMAStatements.S_oeis_a131396
import Mathlib

open OMA.S_oeis_a131396

theorem OMA.solution : type_of% @OMA.S_oeis_a131396.main := by
  intro a hz ha
  have inf (f : ℕ → ℤ) (hf : Function.Injective f) (p : ℤ → Prop)
      (hp : ∀ n, p (f n)) (hn : ∀ n, f n ≠ 0) :
      (Set.ofPred (fun k : ℕ => p (a (k+1)))).Infinite := by
    choose g hg using fun n => ha.2 (f n)
    have hgp (n : ℕ) : g n ≠ 0 := by
      intro h
      exact hn n ((hg n).symm.trans (h ▸ hz))
    have he (n : ℕ) : g n - 1 + 1 = g n := by specialize hgp n; omega
    apply Set.Infinite.mono (s := Set.range (fun n => g n - 1))
    · rintro k ⟨n,rfl⟩
      change p (a (g n - 1 + 1))
      rw [he, hg]; exact hp n
    · apply Set.infinite_range_of_injective
      intro m n h
      change g m - 1 = g n - 1 at h
      apply hf
      rw [← hg, ← hg, ← he m, ← he n, h]
  unfold posPositions negPositions
  rw [Nat.range_nth_of_infinite (inf (fun n => (n : ℤ)+1) (by intro x y h; dsimp at h; omega) (fun z => 0 < z) (by intro n; omega) (by intro n; omega)), Nat.range_nth_of_infinite (inf (fun n => -(n : ℤ)-1) (by intro x y h; dsimp at h; omega) (fun z => z < 0) (by intro n; omega) (by intro n; omega))]
  ext k
  change 0 < a (k+1) ↔ ¬ a (k+1) < 0
  have h : a (k+1) ≠ 0 := by
    intro e
    have heq := ha.1 (e.trans hz.symm)
    omega
  omega
