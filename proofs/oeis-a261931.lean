import OMAStatements.S_oeis_a261931
import Mathlib
open OMA.S_oeis_a261931

private lemma len (k : ℕ) : (terms k).length = 2*k+2 := by
  induction k with
  | zero => decide
  | succ k ih => simp [terms, ih]; omega

private lemma pick {p : List ℕ} {e : ℕ} (h : 2*e ∈ candidates p e) :
    (candidates p e).min?.getD 0 ∈ candidates p e ∧ (candidates p e).min?.getD 0 ≤ 2*e := by
  cases hm : (candidates p e).min? with
  | none => simp_all
  | some m => exact ⟨List.min?_mem hm, (List.min?_eq_some_iff.mp hm).2 _ h⟩

private lemma bound (k : ℕ) : ∀ t ∈ terms k, t < 2*(6*(k+1)-2) := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    let e := 6*(k+1)-2
    have hf : 2*e ∈ candidates (terms k) e := by
      have hn : 2*e ∉ terms k := fun h => (Nat.lt_irrefl _) (ih _ h)
      have he : 2*e ≠ e := by dsimp [e]; omega
      simp [candidates, hn, he]
    have hp := (pick hf).2
    intro t ht
    change t ∈ terms k ++ [e, (candidates (terms k) e).min?.getD 0] at ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with h | rfl | rfl
    · specialize ih _ h; omega
    · dsimp [e]; omega
    · dsimp only [e] at hp ⊢; omega

private lemma universal (k : ℕ) : collatz (2*(k+1)-1) = a (2*(k+1)) ∧
    (collatz (a (2*(k+1)+1)) = a (2*(k+1)) ∨ collatz (a (2*(k+1)+1)) = a (2*(k+1)-1)) := by
  let p := terms k
  let e := 6*(k+1)-2
  let m := (candidates p e).min?.getD 0
  have hl : p.length = 2*k+2 := len k
  have he : a (2*(k+1)) = e := by
    simp only [a, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    change (p ++ [e,m])[2*(k+1)]! = e
    rw [show 2*(k+1) = p.length by omega]; simp
  have hm : a (2*(k+1)+1) = m := by
    unfold a; rw [show (2*(k+1)+1)/2 = k+1 by omega]
    change (p ++ [e,m])[2*(k+1)+1]! = m
    rw [show 2*(k+1)+1 = p.length+1 by omega]; simp
  have hlast : a (2*(k+1)-1) = p[p.length-1]! := by
    unfold a; rw [show (2*(k+1)-1)/2 = k by omega]
    change p[2*(k+1)-1]! = p[p.length-1]!
    rw [show 2*(k+1)-1 = p.length-1 by omega]
  rw [he, hm, hlast]
  have hn : 2*e ∉ p := fun h => (Nat.lt_irrefl _) (bound k _ h)
  have hne : 2*e ≠ e := by dsimp [e]; omega
  have hf : 2*e ∈ candidates p e := by simp [candidates, hn, hne]
  have hmem := (pick hf).1
  change m ∈ candidates p e at hmem
  simp [candidates] at hmem
  constructor
  · simp [collatz,e]; split <;> omega
  · rcases hmem.1 with h | h | h <;> rw [h] <;> simp [collatz,e] <;> split <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a261931.main := by
  refine ⟨?_, by decide, ?_⟩
  · rintro (_ | k) hk
    · omega
    · exact universal k
  · simp only [values, List.isChain_cons_cons, List.isChain_singleton, and_true]
    repeat' apply And.intro
    all_goals first | exact Or.inl (by decide) | exact Or.inr ⟨3, by decide, by decide⟩ | exact Or.inr ⟨1, by decide, by decide⟩ | exact Or.inr ⟨2, by decide, by decide⟩ | exact Or.inr ⟨4, by decide, by decide⟩
