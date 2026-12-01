import OMAStatements.S_mo_477949
import Mathlib

open OMA.S_mo_477949

private lemma clusterCost_eq {g B p : ℕ} (hB : 0 < B)
    (x : Fin (g * B) → Fin p → ℝ) (w : Fin p → ℝ)
    (C : Fin g → Finset (Fin (g * B))) (hC : IsValidClustering C) :
    clusterCost x w C = ∑ i : Fin (g * B), ∑ j : Fin p, w j * x i j := by
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  unfold clusterCost
  have hterm : ∀ s : Fin g,
      (∑ _i ∈ C s, ∑ j : Fin p, w j * ((∑ k ∈ C s, x k j) / (B : ℝ))) =
        ∑ k ∈ C s, ∑ j : Fin p, w j * x k j := by
    intro s
    rw [Finset.sum_const, hC.2.1 s, nsmul_eq_mul, Finset.mul_sum]
    have hinner : (∑ j : Fin p, (B : ℝ) * (w j * ((∑ k ∈ C s, x k j) / (B : ℝ)))) =
        ∑ j : Fin p, ∑ k ∈ C s, w j * x k j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_comm (B : ℝ) (w j), mul_assoc, mul_div_cancel₀ _ hB0, Finset.mul_sum]
    rw [hinner, Finset.sum_comm]
  simp_rw [hterm]
  rw [← Finset.sum_biUnion (fun s₁ _ s₂ _ hs => hC.1 s₁ s₂ hs), hC.2.2]

theorem OMA.solution : type_of% @OMA.S_mo_477949.main := by
  intro g B p _ hB _ x w C hC
  refine ⟨clusterCost_eq hB x w C hC, fun C' hC' => ?_⟩
  rw [clusterCost_eq hB x w C hC, clusterCost_eq hB x w C' hC']
