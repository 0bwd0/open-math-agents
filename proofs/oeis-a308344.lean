import OMAStatements.S_oeis_a308344
import Mathlib

private theorem formula (t : ℕ) : ((6*(t+1)-1)^2-1)/24 = OMA.S_oeis_a308344.pentagonal (t+1) := by
  unfold OMA.S_oeis_a308344.pentagonal
  have h : 6*(t+1)-1 = 6*t+5 := by omega
  have j : 3*(t+1)-1 = 3*t+2 := by omega
  have e : (6*t+5)^2 = 12*((t+1)*(3*t+2))+1 := by ring
  rw [h,j,e]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a308344.main := by
  constructor
  case left =>
    intro a
    constructor
    · rintro ⟨p,hp,P,Q,rfl⟩
      have hn : ¬ 2 ∣ p := fun h => by have := (Nat.dvd_prime P).mp h; omega
      have ht : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime P).mp h; omega
      have hu : ¬ 3 ∣ p+2 := fun h => by have := (Nat.dvd_prime Q).mp h; omega
      have he : p = 6*(p/6+1)-1 := by
        have h := Nat.mod_add_div p 6
        have hb : p%6 < 6 := Nat.mod_lt _ (by decide)
        interval_cases hr : p%6
        · exact (hn ⟨3*(p/6), by omega⟩).elim
        · exact (hu ⟨2*(p/6)+1, by omega⟩).elim
        · exact (hn ⟨3*(p/6)+1, by omega⟩).elim
        · exact (ht ⟨2*(p/6)+1, by omega⟩).elim
        · exact (hn ⟨3*(p/6)+2, by omega⟩).elim
        · omega
      refine ⟨p/6+1, by omega, ⟨by rwa [← he], ?_⟩, ?_⟩
      · have hx : 6*(p/6+1)+1 = p+2 := by omega
        rwa [hx]
      · calc (p^2-1)/24 = ((6*(p/6+1)-1)^2-1)/24 := congrArg (fun x : ℕ => (x^2-1)/24) he
             _ = _ := formula _
    · rintro ⟨k,hk,⟨P,Q⟩,rfl⟩
      obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      refine ⟨6*(t+1)-1, by omega, P, ?_, (formula _).symm⟩
      have hx : 6*(t+1)-1+2 = 6*(t+1)+1 := by omega
      rwa [hx]
  case right =>
    constructor
    · intro H N
      obtain ⟨a,ha,k,hk,⟨P,Q⟩,rfl⟩ := H (3*N^2)
      have h : N < k := by
        by_contra! hh
        have hj : 3*k-1 ≤ 3*N := by omega
        have hm := Nat.mul_le_mul hh hj
        unfold OMA.S_oeis_a308344.pentagonal at ha
        have he : N*(3*N) = 3*N^2 := by ring
        omega
      refine ⟨6*k-1, by omega, P, ?_⟩
      have hx : 6*k-1+2 = 6*k+1 := by omega
      rwa [hx]
    · intro H N
      obtain ⟨p,hp,P,Q⟩ := H (24*N+25)
      have hn : ¬ 2 ∣ p := fun h => by have := (Nat.dvd_prime P).mp h; omega
      have ht : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime P).mp h; omega
      have hu : ¬ 3 ∣ p+2 := fun h => by have := (Nat.dvd_prime Q).mp h; omega
      have he : p = 6*(p/6+1)-1 := by
        have h := Nat.mod_add_div p 6
        have hb : p%6 < 6 := Nat.mod_lt _ (by decide)
        interval_cases hr : p%6
        · exact (hn ⟨3*(p/6), by omega⟩).elim
        · exact (hu ⟨2*(p/6)+1, by omega⟩).elim
        · exact (hn ⟨3*(p/6)+1, by omega⟩).elim
        · exact (ht ⟨2*(p/6)+1, by omega⟩).elim
        · exact (hn ⟨3*(p/6)+2, by omega⟩).elim
        · omega
      refine ⟨_, ?_, p/6+1, by omega, ⟨by rwa [← he], ?_⟩, rfl⟩
      · unfold OMA.S_oeis_a308344.pentagonal
        have hm : p/6+1 ≤ (p/6+1)*(3*(p/6+1)-1) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      · have hx : 6*(p/6+1)+1 = p+2 := by omega
        rwa [hx]
