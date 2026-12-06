import OMAStatements.S_arxiv_2009_04585
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04585.main := by
  intro ι N _ _ v q hq w
  have key : ∀ a : ι → ℕ, (∑ i, a i • v i = w) → ∀ i, a i ≤ (q w).toNat := by
    intro a ha i
    have hqsum : q (∑ j, a j • v j) = q w := by rw [ha]
    rw [map_sum] at hqsum
    have hterm : ∀ j : ι, q (a j • v j) = (a j : ℤ) * q (v j) := by
      intro j
      rw [map_nsmul, nsmul_eq_mul]
    have hsum : (∑ j, (a j : ℤ) * q (v j)) = q w := by
      rw [← hqsum]
      exact Finset.sum_congr rfl fun j _ => (hterm j).symm
    have hle : (a i : ℤ) * q (v i) ≤ ∑ j, (a j : ℤ) * q (v j) := by
      refine Finset.single_le_sum (f := fun j => (a j : ℤ) * q (v j)) ?_ (Finset.mem_univ i)
      intro j _
      exact mul_nonneg (Int.natCast_nonneg _) (hq j).le
    have h1 : (0 : ℤ) ≤ (a i : ℤ) := Int.natCast_nonneg _
    have h2 : (0 : ℤ) < q (v i) := hq i
    have h3 : (a i : ℤ) ≤ q w := by nlinarith only [hle, hsum, h1, h2]
    omega
  have hfin : ({a : ι → ℕ | ∀ i, a i ≤ (q w).toNat}).Finite := by
    have hp : (Set.pi (Set.univ : Set ι) (fun _ : ι => (↑(Finset.range ((q w).toNat + 1)) : Set ℕ))).Finite :=
      Set.Finite.pi (t := fun _ : ι => (↑(Finset.range ((q w).toNat + 1)) : Set ℕ))
        (fun _ => Finset.finite_toSet _)
    have hsub : ({a : ι → ℕ | ∀ i, a i ≤ (q w).toNat}) ⊆
        Set.pi (Set.univ : Set ι) (fun _ : ι => (↑(Finset.range ((q w).toNat + 1)) : Set ℕ)) := by
      intro a ha
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe, Finset.mem_range]
      exact fun i => Nat.lt_succ_of_le (ha i)
    exact hp.subset hsub
  exact hfin.subset (fun a ha => key a ha)
