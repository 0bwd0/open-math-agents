import OMAStatements.S_mo_220160
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_220160.main := by
  intro N n _ hinj
  classical
  have hA : ∀ v, OMA.S_mo_220160.A n v ≤ N := by
    intro v
    unfold OMA.S_mo_220160.A
    calc _ ≤ (Finset.univ : Finset (Fin N)).card := by
          apply Finset.card_le_card_of_injOn (fun p => p.1) (fun _ _ => Finset.mem_univ _)
          intro p hp q hq hpq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hq
          have e1 := hp.2
          have e2 := hq.2
          have hpq' : p.1 = q.1 := hpq
          rw [hpq'] at e1
          have h2 : (n p.2 : ℤ) = n q.2 := by omega
          exact Prod.ext hpq' (hinj (by exact_mod_cast h2))
      _ = N := by simp
  have hAeq : ∀ v, OMA.S_mo_220160.A n v =
      ((Finset.univ.filter fun p : Fin N × Fin N => p.1 ≠ p.2).filter
        fun p => (n p.1 : ℤ) - n p.2 = v).card := by
    intro v
    unfold OMA.S_mo_220160.A
    rw [Finset.filter_filter]
  have hsum : ∑ v ∈ OMA.S_mo_220160.diffs n, OMA.S_mo_220160.A n v ≤ N ^ 2 := by
    rw [Finset.sum_congr rfl (fun v _ => hAeq v)]
    unfold OMA.S_mo_220160.diffs
    rw [← Finset.card_eq_sum_card_image]
    calc _ ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = N ^ 2 := by simp [sq]
  calc ∑ v ∈ OMA.S_mo_220160.diffs n, OMA.S_mo_220160.A n v ^ 2
      ≤ ∑ v ∈ OMA.S_mo_220160.diffs n, N * OMA.S_mo_220160.A n v := by
        apply Finset.sum_le_sum
        intro v _
        rw [sq]
        exact Nat.mul_le_mul_right _ (hA v)
    _ = N * ∑ v ∈ OMA.S_mo_220160.diffs n, OMA.S_mo_220160.A n v := by rw [Finset.mul_sum]
    _ ≤ N * N ^ 2 := Nat.mul_le_mul_left _ hsum
    _ = N ^ 3 := by ring

