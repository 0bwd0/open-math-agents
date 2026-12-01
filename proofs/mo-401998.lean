import OMAStatements.S_mo_401998
import Mathlib
open OMA.S_mo_401998
private lemma headpos (k : ℕ) {s : List ℕ} (h : s ∈ compositions (k+1)) : ∃ r t, s = (r+1)::t := by
  induction k generalizing s with
  | zero => simp [compositions] at h; exact ⟨0, [], h⟩
  | succ k ih =>
    simp only [compositions, Finset.mem_union, Finset.mem_image] at h
    rcases h with ⟨t, _, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨0,t,rfl⟩
    · obtain ⟨r,u,rfl⟩ := ih ht
      exact ⟨r+1,u,rfl⟩
private lemma bumpinj : Function.Injective bump := by
  intro x y h
  cases x <;> cases y <;> simp_all [bump]
private lemma rising (n m : ℕ) : n.ascFactorial (m+3) = n.ascFactorial 3 * (n+3).ascFactorial m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m+1+3 = (m+3)+1 by omega, Nat.ascFactorial_succ, ih, Nat.ascFactorial_succ (k := m)]
    ring
private lemma calcSum (q : ℂ) (k n : ℕ) : (∑ rs ∈ compositions k, weight q n rs) = tabulate q k n := by
  induction k generalizing n with
  | zero => simp [compositions,weight,tabulate]
  | succ k ih =>
    cases k with
    | zero => simp [compositions,weight,tabulate]
    | succ k =>
      have ci : Function.Injective (List.cons (1 : ℕ)) := List.cons_injective
      rw [compositions, Finset.sum_union, Finset.sum_image ci.injOn, Finset.sum_image bumpinj.injOn, tabulate, ← ih (n+2), ← ih (n+3)]
      · rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
        apply congrArg₂ (· + ·)
        · apply Finset.sum_congr rfl
          intro t ht
          simp [weight,show n+3-1=n+2 by omega]
        · apply Finset.sum_congr rfl
          intro t ht
          obtain ⟨r,u,rfl⟩ := headpos k ht
          simp only [bump, weight]
          rw [show 3*(r+1+1) = 3*(r+1)+3 by omega, rising, Nat.cast_mul, show n+(3*(r+1)+3)-1=n+3+3*(r+1)-1 by omega]
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
      · rw [Finset.disjoint_left]
        intro s hs hs'
        obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨u,hu,h⟩ := Finset.mem_image.mp hs'
        obtain ⟨r,v,rfl⟩ := headpos k hu
        simp [bump] at h

theorem OMA.solution : type_of% @OMA.S_mo_401998.main := by
  intro a ha k n
  exact calcSum _ k n
