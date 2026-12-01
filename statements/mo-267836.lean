import Mathlib

/-!
# RSK on matrices with non-integer values
[Source](https://mathoverflow.net/questions/267836)
-/

namespace OMA.S_mo_267836

/-- Interlacing of two length-`n` real vectors:
`big 0 ≥ small 0 ≥ big 1 ≥ small 1 ≥ ... ≥ big (n-1) ≥ small (n-1)`. -/
def Interlaces {n : ℕ} (big small : Fin n → ℝ) : Prop :=
  (∀ k : Fin n, small k ≤ big k) ∧
  (∀ (k : ℕ) (hk : k + 1 < n), big ⟨k + 1, hk⟩ ≤ small ⟨k, by omega⟩)

/-- A real Gelfand-Tsetlin pattern (continuous semistandard Young tableau) of size `n`,
represented as a sequence of `n + 1` interlacing non-negative vectors starting from `0`.
Its shape is `val (Fin.last n)` and its top-row length (for `n > 0`) is `val (Fin.last n) ⟨0, hn⟩`. -/
structure RealGT (n : ℕ) where
  val : Fin (n + 1) → Fin n → ℝ
  zero_row : ∀ k, val 0 k = 0
  nonneg : ∀ r k, 0 ≤ val r k
  interlace : ∀ r : Fin n, Interlaces (val r.succ) (val r.castSucc)

/-- A pair of real Gelfand-Tsetlin patterns (real-valued tableaux) of the same shape. -/
structure RealTableauxPair (n : ℕ) where
  P : RealGT n
  Q : RealGT n
  same_shape : P.val (Fin.last n) = Q.val (Fin.last n)

/-- `n × n` real matrices with non-negative entries. -/
abbrev NonnegMatrix (n : ℕ) :=
  { A : Matrix (Fin n) (Fin n) ℝ // ∀ i j, 0 ≤ A i j }

/-- An up-right (monotone) lattice path from `(0, 0)` to `(n - 1, n - 1)` in an `n × n` grid. -/
structure UpRightPath (n : ℕ) (hn : 0 < n) where
  pos : Fin (2 * n - 1) → Fin n × Fin n
  start_eq : pos ⟨0, by omega⟩ = (⟨0, hn⟩, ⟨0, hn⟩)
  end_eq : pos ⟨2 * n - 2, by omega⟩ = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)
  step : ∀ (t : ℕ) (ht : t + 1 < 2 * n - 1),
    ((pos ⟨t + 1, ht⟩).1.val = (pos ⟨t, by omega⟩).1.val + 1 ∧
      (pos ⟨t + 1, ht⟩).2 = (pos ⟨t, by omega⟩).2) ∨
    ((pos ⟨t + 1, ht⟩).1 = (pos ⟨t, by omega⟩).1 ∧
      (pos ⟨t + 1, ht⟩).2.val = (pos ⟨t, by omega⟩).2.val + 1)

/-- The weight of an up-right path is the sum of the matrix entries it visits. -/
noncomputable def pathWeight {n : ℕ} {hn : 0 < n}
    (A : Matrix (Fin n) (Fin n) ℝ) (p : UpRightPath n hn) : ℝ :=
  ∑ t : Fin (2 * n - 1), A (p.pos t).1 (p.pos t).2

theorem main : ∀ (n : ℕ) (hn : 0 < n),
    ∃ Φ : NonnegMatrix n ≃ RealTableauxPair n,
      (∀ A : NonnegMatrix n,
        (∀ p : UpRightPath n hn,
          pathWeight A.1 p ≤ (Φ A).P.val (Fin.last n) ⟨0, hn⟩) ∧
        (∃ p : UpRightPath n hn,
          pathWeight A.1 p = (Φ A).P.val (Fin.last n) ⟨0, hn⟩)) ∧
      (∀ A : NonnegMatrix n,
        (∀ i j, ∃ m : ℕ, A.1 i j = m) →
        (∀ r k, ∃ m : ℕ, (Φ A).P.val r k = m) ∧
        (∀ r k, ∃ m : ℕ, (Φ A).Q.val r k = m)) ∧
      (∀ A : NonnegMatrix n,
        (∀ j : Fin n,
          (∑ k : Fin n, (Φ A).P.val j.succ k) - (∑ k : Fin n, (Φ A).P.val j.castSucc k) =
            ∑ i : Fin n, A.1 i j) ∧
        (∀ i : Fin n,
          (∑ k : Fin n, (Φ A).Q.val i.succ k) - (∑ k : Fin n, (Φ A).Q.val i.castSucc k) =
            ∑ j : Fin n, A.1 i j)) ∧
      (∀ A : NonnegMatrix n,
        let AT : NonnegMatrix n := ⟨A.1.transpose, fun i j => A.2 j i⟩
        (Φ AT).P = (Φ A).Q ∧ (Φ AT).Q = (Φ A).P) := by
  sorry

end OMA.S_mo_267836
