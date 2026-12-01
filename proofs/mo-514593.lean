import OMAStatements.S_mo_514593
import Mathlib

open OMA.S_mo_514593

theorem OMA.solution : type_of% @OMA.S_mo_514593.main := by
  intro V _ G hc ht hf o K hd
  let A := (B G o 1).ncard
  have dy (n : ℕ) : (B G o (2^n)).ncard ≤ A * K^n := by
    induction n with
    | zero => simp [A]
    | succ n ih =>
      calc
        _ ≤ K * (B G o (2^n)).ncard := hd n
        _ ≤ K * (A * K^n) := Nat.mul_le_mul_left _ ih
        _ = _ := by ring
  refine ⟨A*K, K, ?_⟩
  intro x r
  obtain ⟨e, he⟩ := ht o x
  have hdist : ∀ a b : V, G.dist (e a) (e b) = G.dist a b := by
    intro a b
    apply le_antisymm
    · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
      have h := G.dist_le (SimpleGraph.Walk.map e.toHom p)
      rw [SimpleGraph.Walk.length_map] at h
      simpa [hp] using h
    · obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist (e a) (e b)
      have h := G.dist_le (SimpleGraph.Walk.map e.symm.toHom p)
      rw [SimpleGraph.Walk.length_map] at h
      simpa [hp] using h
  have eqc : (B G o r).ncard = (B G x r).ncard := by
    subst x
    apply Set.ncard_congr (fun a _ => e a)
    · intro a ha
      change G.dist (e o) (e a) ≤ r
      rw [hdist]
      exact ha
    · intro a b _ _ h
      exact e.injective h
    · intro b hb
      refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
      change G.dist o (e.symm b) ≤ r
      rw [← hdist]
      change G.dist (e o) b ≤ r at hb
      simpa using hb
  rw [← eqc]
  let n := Nat.log 2 (r+1)
  have hr : r ≤ 2^(n+1) := by
    change r ≤ 2 ^ (Nat.log 2 (r+1) + 1)
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (r+1)
    omega
  have low : 2^n ≤ r+1 := Nat.pow_log_le_self 2 (by omega)
  have hk : K ≤ 2^K := Nat.lt_two_pow_self.le
  calc
    _ ≤ (B G o (2^(n+1))).ncard := Set.ncard_le_ncard (fun a ha => le_trans ha hr) (hf _ _)
    _ ≤ A * K^(n+1) := dy _
    _ = (A*K) * K^n := by ring
    _ ≤ (A*K) * (2^K)^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk n)
    _ = (A*K) * (2^n)^K := by rw [← pow_mul, Nat.mul_comm K n, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left low K)
