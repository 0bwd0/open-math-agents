import OMAReductions.R_oeis_a373867_R1

-- Reduction oeis-a373867.R1.H2.R1 of step oeis-a373867.R1.H2
-- Credit: @Oceanswave

namespace OMA.R_oeis_a373867_R1_H2_R1



/-- If two odd squares differ by a power of two, their roots differ by two. -/
theorem squareDifference {m s z : ℕ} (hs : Odd s) (he : 2 ^ m + s^2 = z^2) :
    z = s+2 ∧ 2^m = 4*(s+1) := by
  have power : 0 < 2^m := by positivity
  have bigger : s < z := by nlinarith
  have factor : (z-s)*(z+s) = 2^m := by
    have h := Nat.sub_add_cancel bigger.le
    nlinarith only [h, he, congrArg (fun n : ℕ => n * (z+s)) h]
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show z-s ∣ 2^m from ⟨z+s,factor.symm⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show z+s ∣ 2^m from ⟨z-s, by rw [mul_comm,factor]⟩)
  obtain ⟨u,hu⟩ := hs
  have hlt : i < j := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have evenPow {a : ℕ} (h : 2 ≤ a) : 4 ∣ 2^a := by
    exact (show 2^2 ∣ 2^a from pow_dvd_pow 2 h)
  have hi2 : i < 2 := by
    by_contra! h
    have a := evenPow h
    have b := evenPow (h.trans hlt.le)
    omega
  have zi : z = s+2 := by
    interval_cases i
    · simp at hi
      cases j with
      | zero => omega
      | succ j =>
        rw [pow_succ] at hj
        omega
    · simp at hi
      omega
  constructor
  · exact zi
  · nlinarith [he,zi,congrArg (fun w : ℕ => w^2) zi]

private theorem two_growth {y : ℕ} (hy : 5 ≤ y) : 4*(y+1) < 2^y := by
  induction y, hy using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- For an odd y > 1 and a power of two x > 1, x^y + y^x is never square. -/
theorem noSquare {t y z : ℕ} (ht : 0 < t) (hy : 1 < y) (odd : Odd y) :
    (2^t)^y + y^(2^t) ≠ z^2 := by
  cases t with
  | zero => omega
  | succ k =>
    intro h
    let s := y^(2^k)
    have he : 2^((k+1)*y) + s^2 = z^2 := by
      simpa only [s,pow_succ 2 k,pow_mul] using h
    obtain ⟨_,diff⟩ := squareDifference (s := s) odd.pow he
    cases k with
    | zero =>
      change 2^(1*y) = 4*(y^1+1) at diff
      simp at diff
      have lt : y < 5 := by
        by_contra! big
        have := two_growth big
        omega
      obtain ⟨u,hu⟩ := odd
      have : y=3 := by omega
      rw [this] at diff
      norm_num at diff
    | succ k =>
      have sq : s%4 = 1 := by
        change (y^(2^(k+1)))%4=1
        rw [pow_succ 2 k,pow_mul]
        apply OMA.R_oeis_a373867_R1.sq_mod4_odd
        exact Nat.odd_iff.mp odd.pow
      have exp : 4 ≤ (k+1+1)*y := by nlinarith
      have hd := (pow_dvd_pow 2 exp : 2^4 ∣ 2^((k+1+1)*y))
      norm_num at hd
      omega


/-- The square case remaining after removing all powers of two as even arguments. -/
def H1 : Prop := ∀ e o q z : ℕ, 1 < e → 1 < o → Even e → Odd o →
    q.Prime → Odd q → q ∣ e → e^o + o^e ≠ z^2

/-- For other perfect powers it suffices to exclude odd prime exponents. -/
def H2 : Prop := ∀ e o p z : ℕ, 1 < e → 1 < o → Even e → Odd o →
    p.Prime → Odd p → e^o + o^e ≠ z^p

theorem oriented (hs : H1) (hp : H2) {e o : ℕ} (he : 1 < e)
    (ho : 1 < o) (ev : Even e) (od : Odd o) :
    ¬ OMA.S_oeis_a373867.IsPerfectPower (e^o + o^e) := by
  rintro ⟨_,a,b,hb,hab⟩
  obtain ⟨p,prime,k,hk⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have eq : e^o + o^e = (a^k)^p := by rw [← hab,hk,mul_comm p,pow_mul]
  rcases eq_or_ne p 2 with rfl | ne
  · obtain ⟨t,m,odd,hm⟩ := Nat.exists_eq_two_pow_mul_odd (show e ≠ 0 by omega)
    by_cases one : m = 1
    · rw [one,mul_one] at hm
      have ht : 0 < t := by
        by_contra! h
        simp [show t=0 by omega] at hm
        omega
      rw [hm] at eq
      exact noSquare ht ho od eq
    · obtain ⟨q,pr,div⟩ := Nat.exists_prime_and_dvd one
      have nq : q ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr div)
      exact hs e o q _ he ho ev od pr (pr.odd_of_ne_two nq)
        (div.trans (hm ▸ dvd_mul_left m (2^t))) eq
  · exact hp e o p _ he ho ev od prime (prime.odd_of_ne_two ne) eq

theorem main : H1 → H2 → OMA.R_oeis_a373867_R1.H2 := by
  intro hs hp x y hx hxy parity
  have hy : 1 < y := by omega
  rcases Nat.even_or_odd x with ev | od
  · have oddY : Odd y := Nat.odd_iff.mpr (by have := Nat.even_iff.mp ev; omega)
    exact oriented hs hp hx hy ev oddY
  · have evenY : Even y := Nat.even_iff.mpr (by have := Nat.odd_iff.mp od; omega)
    simpa only [add_comm] using oriented hs hp hy hx evenY od

end OMA.R_oeis_a373867_R1_H2_R1
