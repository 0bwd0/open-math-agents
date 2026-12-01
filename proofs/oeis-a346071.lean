import OMAStatements.S_oeis_a346071
import Mathlib
open OMA.S_oeis_a346071
private def M (k : ℕ) := 72*k^2+16*k+2
private def X (k : ℕ) := 60*k^2+10*k-1
private def Y (k : ℕ) := 48*k^2+8*k+2
private def Z (k : ℕ) := 36*k^2+22*k+1
private theorem family (k : ℕ) (hk : 4 ≤ k) : X k > Y k ∧ Y k > Z k ∧ Z k > 0 ∧ M k ^3 = X k ^3 + Y k ^3 + Z k ^3 ∧ (M k + Y k + 2*Z k)*k = (2*X k)*k + (3*k+1)*(M k-Y k) := by
  unfold X Y Z M
  have h : 1 ≤ 60*k^2+10*k := by omega
  have h' : 48*k^2+8*k+2 ≤ 72*k^2+16*k+2 := by omega
  zify [h,h'] at *
  refine ⟨by nlinarith, by nlinarith [mul_nonneg (show (0:ℤ) ≤ k by positivity) (show (0:ℤ) ≤ k-4 by omega)], by positivity, by ring, by ring⟩
theorem OMA.solution : type_of% @OMA.S_oeis_a346071.main := by
  intro n hn
  classical
  let k (i : Fin n) := i.val+4
  let D := ∏ i : Fin n, M (k i)
  let c (i : Fin n) := D / M (k i)
  have hm (i : Fin n) : 0 < M (k i) := by unfold M; positivity
  have hd : 0 < D := Finset.prod_pos (fun i _ => hm i)
  have hc (i : Fin n) : c i * M (k i) = D := Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hp (i : Fin n) : 0 < c i := by by_contra! h; have := hc i; simp [Nat.eq_zero_of_le_zero h] at this; omega
  let f (i : Fin n) := (c i * X (k i), c i * Y (k i), c i * Z (k i))
  have H (i : Fin n) := family (k i) (by dsimp [k]; omega)
  have hq : qualifies n D := by
    refine ⟨f, ?_, ?_⟩
    · intro i j e
      have ex := congrArg Prod.fst e
      have ey := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) e
      have ez := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) e
      dsimp [f] at ex ey ez
      have iden (a : Fin n) : (D+c a*Y (k a)+2*(c a*Z (k a)))*k a = 2*(c a*X (k a))*k a + (3*k a+1)*(D-c a*Y (k a)) := by
        rw [← hc a, ← Nat.mul_sub_left_distrib]
        linear_combination (norm := ring_nf) c a * (H a).2.2.2.2
      have hi := iden i
      rw [ex,ey,ez] at hi
      have hj := iden j
      have lt : c j * Y (k j) < D := by rw [← hc j]; apply Nat.mul_lt_mul_of_pos_left _ (hp j); unfold M Y; dsimp [k]; nlinarith
      have eqk : k i = k j := by
        rcases lt_trichotomy (k i) (k j) with h|h|h
        · nlinarith only [congrArg (· * k j) hi, congrArg (· * k i) hj, Nat.mul_lt_mul_of_pos_right h (Nat.sub_pos_of_lt lt)]
        · exact h
        · nlinarith only [congrArg (· * k j) hi, congrArg (· * k i) hj, Nat.mul_lt_mul_of_pos_right h (Nat.sub_pos_of_lt lt)]
      apply Fin.ext; dsimp [k] at eqk; omega
    · intro i
      dsimp [f]
      refine ⟨Nat.mul_lt_mul_of_pos_left (H i).1 (hp i), Nat.mul_lt_mul_of_pos_left (H i).2.1 (hp i), Nat.mul_pos (hp i) (H i).2.2.1, ?_⟩
      rw [← hc i, mul_pow, (H i).2.2.2.1]; ring
  have he : ∃ s, qualifies n s := ⟨D,hq⟩
  exact ⟨Nat.find he, Nat.find_spec he, fun _ hs => Nat.find_min' he hs⟩
