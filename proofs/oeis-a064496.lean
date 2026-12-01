import OMAStatements.S_oeis_a064496
import Mathlib

open OMA.S_oeis_a064496

theorem OMA.solution : type_of% @OMA.S_oeis_a064496.main := by
  intro n
  dsimp only
  let p := primeTerm n
  have hi : Set.Infinite {q : ℕ | Nat.Prime q ∧ q % 8 = 1} := by
    apply Set.infinite_of_forall_exists_gt
    intro m
    obtain ⟨q,hq,hgt,hmod⟩ := Nat.exists_prime_gt_modEq_one m (by decide : 8 ≠ 0)
    exact ⟨q, ⟨hq,hmod⟩, hgt⟩
  have hp : Nat.Prime p ∧ p % 8 = 1 := Nat.nth_mem_of_infinite hi n
  have h3 := hp.1.eq_one_or_self_of_dvd 3
  have hr : p % 12 = 1 ∨ p % 12 = 5 := by
    by_contra! h
    have hd : 3 ∣ p := by omega
    specialize h3 hd
    omega
  rcases hr with h | h
  · have hcase : p % 3 = 1 := by omega
    rw [if_neg (by omega)]
    constructor
    · constructor
      · change (11*p+1)%12 = 0
        omega
      · intro t ht
        change (t*p+1)%12 = 0 at ht
        rw [Nat.add_mod, Nat.mul_mod, h] at ht
        omega
    · omega
  · have hcase : p % 3 = 2 := by omega
    rw [if_pos (by omega)]
    constructor
    · constructor
      · change (7*p+1)%12 = 0
        omega
      · intro t ht
        change (t*p+1)%12 = 0 at ht
        rw [Nat.add_mod, Nat.mul_mod, h] at ht
        omega
    · intro _
      let b := (p+1)/3
      have hb : 3*b = p+1 := by dsimp [b]; omega
      refine ⟨p,b,p*b,hp.1.pos,by omega,Nat.mul_pos hp.1.pos (by omega),?_⟩
      change 4*p*b*(p*b) = p*(b*(p*b)+p*(p*b)+p*b)
      nlinarith only [congrArg (fun x : ℕ => p*p*b*x) hb]
