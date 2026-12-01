import OMAStatements.S_mo_33359
import Mathlib
open Finset OMA.S_mo_33359
private def wt {n : ℕ} (s : Shape n) := ∑ i, i.val * (s.val i : ℕ)
private def canonTab {n : ℕ} (s : Shape n) : Counts n := fun i j => if i = j then s.val i else 0
private theorem canonValid {n : ℕ} (s : Shape n) : Valid s s (canonTab s) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; simp [canonTab, apply_ite Fin.val, Finset.sum_ite_eq]
  · intro j; simp [canonTab, apply_ite Fin.val, Finset.sum_ite_eq']
  · intro i j h; simp [canonTab, ne_of_gt h]
  · intro i k h
    let u : Fin n := ⟨i.val+1,h⟩
    change (∑ j ∈ univ.filter (· ≤ k), ((canonTab s u j : Fin _) : ℕ)) ≤ _
    by_cases huk : u ≤ k
    · have hik : i < k := lt_of_lt_of_le (show i < u from Nat.lt_succ_self _) huk
      simpa [canonTab, apply_ite Fin.val, Finset.sum_ite_eq, huk, hik] using (show (s.val u : ℕ) ≤ (s.val i : ℕ) from s.property.1 (show i ≤ u from Nat.le_succ _))
    · simp [canonTab, apply_ite Fin.val, Finset.sum_ite_eq, huk]
private theorem rigid {n : ℕ} {s t : Shape n} {a : Counts n} (h : Valid s t a) (hw : wt t ≤ wt s) : a = canonTab s ∧ s = t := by
  classical
  have zero : ∀ i j, i ≠ j → a i j = 0 := by
    intro i j hij
    by_contra hn
    have lt : i < j := lt_of_le_of_ne (le_of_not_gt (fun e => hn (h.2.2.1 i j e))) hij
    have hl : wt s < wt t := by
      unfold wt
      simp_rw [← h.1, ← h.2.1, Finset.mul_sum]
      rw [Finset.sum_comm]
      have le (v u : Fin n) : v.val * (a v u : ℕ) ≤ u.val * (a v u : ℕ) := by
        by_cases e : u < v
        · simp [h.2.2.1 v u e]
        · exact Nat.mul_le_mul_right _ (le_of_not_gt e : v ≤ u)
      apply Finset.sum_lt_sum (fun u _ => Finset.sum_le_sum (fun v _ => le v u))
      refine ⟨j, mem_univ _, Finset.sum_lt_sum (fun v _ => le v j) ⟨i, mem_univ _, ?_⟩⟩
      exact Nat.mul_lt_mul_of_pos_right lt (Nat.pos_of_ne_zero (fun e => hn (Fin.ext e)))
    omega
  have eqr (i : Fin n) : a i i = s.val i := by
    apply Fin.ext
    rw [← h.1 i, Finset.sum_eq_single i]
    · intro j _ hji; simp [zero i j hji.symm]
    · simp
  have ea : a = canonTab s := by
    funext i j
    by_cases e : i = j
    · subst j; simp [canonTab, eqr]
    · simp [canonTab, e, zero i j e]
  refine ⟨ea, Subtype.ext (funext (fun j => Fin.ext ?_))⟩
  simpa [ea, canonTab, apply_ite Fin.val, Finset.sum_ite_eq'] using h.2.1 j
private theorem step {n : ℕ} {s t : Shape n} (h : wt t ≤ wt s) : (-(K n - 1)) s t = 0 := by
  classical
  by_cases e : s = t
  · subst t
    have he : univ.filter (Valid s s) = {canonTab s} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hv => (rigid hv h).1, fun eq => eq ▸ canonValid s⟩
    simp [K, Matrix.sub_apply, he]
  · have he : univ.filter (Valid s t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact e (rigid (mem_filter.mp ha).2 h).2
    simp [K, Matrix.sub_apply, e, he]
private theorem vanish {n : ℕ} (m : ℕ) (s t : Shape n) (h : wt t < wt s + m) : chains n m s t = 0 := by
  classical
  induction m generalizing s t with
  | zero =>
    have ne : s ≠ t := by rintro rfl; omega
    simp [chains, ne]
  | succ m ih =>
    rw [chains, pow_succ, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hu : wt u < wt s + m
    · exact mul_eq_zero_of_left (ih s u hu) _
    · exact mul_eq_zero_of_right _ (step (by omega))
private theorem flipTerm (n : ℕ) (p : ℕ × Bool) : toggle (toggle p) = p ∧ (p ≠ (0,false) → term n (toggle p) = - term n p) := by
  rcases p with ⟨m,b⟩
  cases b <;> cases m <;> simp [toggle, term, chains, pow_succ] <;> rw [← mul_neg, neg_sub]
theorem OMA.solution : type_of% @OMA.S_mo_33359.main := by
  classical
  intro n hn
  have bound (s : Shape n) : wt s ≤ n*n := by
    calc wt s ≤ ∑ i, n * (s.val i : ℕ) := sum_le_sum (fun i _ => Nat.mul_le_mul_right _ i.isLt.le)
         _ = n*n := by rw [← mul_sum, s.property.2]
  have hz : chains n (n*n+1) = 0 := by
    ext s t
    exact vanish _ _ _ (by have := bound t; omega)
  have prod : inverseChains n * K n = 1 := by
    have cancel (m : ℕ) : chains n m * (K n - 1) = -chains n (m+1) := by
      simpa [toggle, term] using (flipTerm n (m+1,false)).2 (by simp)
    have split (m : ℕ) : (∑ i ∈ range m, chains n i) * K n = 1 - chains n m := by
      induction m with
      | zero => simp [chains]
      | succ m ih =>
        rw [sum_range_succ, add_mul, ih]
        have c := cancel m
        rw [mul_sub, mul_one] at c
        rw [sub_eq_iff_eq_add.mp c]
        abel
    simpa [inverseChains, hz] using split (n*n+1)
  exact ⟨flipTerm n, (Matrix.inv_eq_left_inv prod).symm, prod⟩
