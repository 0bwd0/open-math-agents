import OMAStatements.S_oeis_a326929
import Mathlib.Data.List.Palindrome

/-! Chai Wah Wu conjectured that every member of A326929 above ten lies in one
of two prime families. When the member is prime, its divisor mean is (p+1)/2.
The decimal carry equations force this mean to consist entirely of sixes and
determine the prime exactly. The composite case is split into the possible
factorizations and a digit equation for twice a prime.

Source: https://oeis.org/A326929. Formalization: @Venkat-RJ. -/
namespace OMA.R_oeis_a326929_R1
open OMA.S_oeis_a326929

private theorem strip {s : List ℕ} (hs : s.Palindrome) {n : ℕ} (hlen : s.length = n+2) :
    ∃ e t, s = e :: (t ++ [e]) ∧ t.Palindrome ∧ t.length = n := by
  cases hs with
  | nil => simp at hlen
  | singleton d => simp at hlen
  | cons_concat d hp => exact ⟨d, _, rfl, hp, by simpa using hlen⟩

private theorem wrap_value (d : ℕ) (s : List ℕ) :
    Nat.ofDigits 10 (d :: (s ++ [d])) = d*(10*10^s.length)+10*Nat.ofDigits 10 s+d := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton]
  ring

private theorem middle {q p : List ℕ} (hq : q.Palindrome) (hp : p.Palindrome)
    (bdq : ∀ d ∈ q, d < 10) (bdp : ∀ d ∈ p, d < 10)
    (hlen : p.length = q.length+1)
    (heq : Nat.ofDigits 10 p = 2*10^q.length+2*Nat.ofDigits 10 q+1) :
    3*Nat.ofDigits 10 q+2 = 2*10^q.length := by
  induction hq generalizing p with
  | nil => simp
  | singleton d =>
    obtain ⟨e,t,rfl,_,ht⟩ := strip hp (n := 0) (by simpa using hlen)
    have : t = [] := List.length_eq_zero_iff.mp ht
    subst t
    have hd := bdq d (by simp)
    have hE := bdp e (by simp)
    simp [Nat.ofDigits_cons] at heq ⊢
    omega
  | @cons_concat d q hq ih =>
    obtain ⟨e,t,rfl,ht,hsize⟩ := strip hp (n := q.length+1) (by simpa [Nat.add_assoc] using hlen)
    have hd := bdq d (by simp)
    have he := bdp e (by simp)
    have bq : ∀ j ∈ q, j < 10 := fun j hj => bdq j (by simp [hj])
    have bt : ∀ j ∈ t, j < 10 := fun j hj => bdp j (by simp [hj])
    have uq := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) bq
    have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) bt
    rw [hsize,pow_succ] at ut
    have hbase : 0 < 10^q.length := by positivity
    simp only [wrap_value, hsize, List.length_cons, List.length_append, List.length_nil, Nat.zero_add,
      pow_succ] at heq
    have digits : d = 6 ∧ e = 3 := by
      interval_cases d <;> interval_cases e <;> norm_num at heq ⊢ <;> omega
    obtain ⟨rfl,rfl⟩ := digits
    have grow : Nat.ofDigits 10 t = 2*10^q.length+2*Nat.ofDigits 10 q+1 := by omega
    have hrec := ih ht bq bt hsize grow
    simp only [wrap_value, List.length_cons, List.length_append, List.length_nil, Nat.zero_add, pow_succ]
    omega

/-- Integer doubling couples the first and last digits. After the first pair
is removed, the same carry equation holds for every smaller interior pair. -/
private theorem double_pal {q p : List ℕ} (hq : q.Palindrome) (hp : p.Palindrome)
    (bq : ∀ d ∈ q, d < 10) (bp : ∀ d ∈ p, d < 10)
    (lengths : p.length = q.length ∨ p.length = q.length+1)
    (heq : Nat.ofDigits 10 p+1 = 2*Nat.ofDigits 10 q) (hlarge : 10 < Nat.ofDigits 10 p) :
    3*Nat.ofDigits 10 q+2 = 2*10^q.length := by
  cases hq with
  | nil => simp at heq
  | singleton d =>
    have hd := bq d (by simp)
    have low := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) bp
    rcases lengths with h | h
    · simp [h] at low; omega
    · obtain ⟨e,t,rfl,_,ht⟩ := strip hp (n := 0) (by simpa using h)
      have : t = [] := List.length_eq_zero_iff.mp ht
      subst t
      simp [Nat.ofDigits_cons] at heq ⊢
      omega
  | @cons_concat d q hq =>
    have hd := bq d (by simp)
    have iq : ∀ j ∈ q, j < 10 := fun j hj => bq j (by simp [hj])
    have uq := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) iq
    have hbase : 0 < 10^q.length := by positivity
    rcases lengths with h | h
    · obtain ⟨e,t,rfl,ht,hs⟩ := strip hp (n := q.length) (by simpa using h)
      have he := bp e (by simp)
      have it : ∀ j ∈ t, j < 10 := fun j hj => bp j (by simp [hj])
      have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) it
      rw [hs] at ut
      simp only [wrap_value, hs] at heq
      interval_cases d <;> interval_cases e <;> norm_num at heq <;> omega
    · obtain ⟨e,t,rfl,ht,hs⟩ := strip hp (n := q.length+1) (by simpa [Nat.add_assoc] using h)
      have he := bp e (by simp)
      have it : ∀ j ∈ t, j < 10 := fun j hj => bp j (by simp [hj])
      have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) it
      rw [hs,pow_succ] at ut
      simp only [wrap_value, hs, pow_succ] at heq
      have digits : d = 6 ∧ e = 1 := by
        interval_cases d <;> interval_cases e <;> norm_num at heq ⊢ <;> omega
      obtain ⟨rfl,rfl⟩ := digits
      have grow : Nat.ofDigits 10 t = 2*10^q.length+2*Nat.ofDigits 10 q+1 := by omega
      have hrec := middle hq ht iq it hs grow
      simp [wrap_value, pow_succ] at *; omega

/-- A prime with a palindromic divisor mean must belong to the first family. -/
theorem prime_case {p : ℕ} (hlarge : 10 < p) (hp : p.Prime) (hs : spec p) :
    ∃ a : ℕ, inA a ∧ p = (4*10^a-7)/3 := by
  obtain ⟨all,hd,hq⟩ := hs
  have hpal : Pal p := all p (Nat.mem_divisors.mpr ⟨dvd_rfl,hp.ne_zero⟩)
  have hne : (1 : ℕ) ≠ p := by omega
  simp [hp.divisors, hne, Nat.add_comm 1] at hd hq
  let q := (p+1)/2
  have heq : p+1 = 2*q := by dsimp [q]; omega
  have hqpos : 0 < q := by omega
  have hle := Nat.le_length_digits_le 10 q p (by omega)
  have hup := Nat.le_length_digits_le 10 p (10*q) (by omega)
  rw [Nat.digits_base_mul (by decide) hqpos, List.length_cons] at hup
  have lengths : (Nat.digits 10 p).length = (Nat.digits 10 q).length ∨
      (Nat.digits 10 p).length = (Nat.digits 10 q).length+1 := by omega
  have palq : Pal q := by exact hq
  have hbound := double_pal (List.Palindrome.of_reverse_eq palq) (List.Palindrome.of_reverse_eq hpal)
    (fun _ h => Nat.digits_lt_base (by decide) h) (fun _ h => Nat.digits_lt_base (by decide) h)
    lengths (by simpa only [Nat.ofDigits_digits] using heq)
      (by simpa only [Nat.ofDigits_digits] using hlarge)
  rw [Nat.ofDigits_digits] at hbound
  let a := (Nat.digits 10 q).length
  change 3*q+2 = 2*10^a at hbound
  have hmod (n : ℕ) : 10^n % 9 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hm := hmod a
  have htag : 3*((10^a-1)/9)+10^a-2 = p := by omega
  exact ⟨a, by simpa [inA,htag] using hp, by omega⟩

/-- The remaining digit question for a term that is twice a prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 10 < 2*p → spec (2*p) →
  ∃ a : ℕ, 3*p+7 = 4*10^a

/-- Every composite term exceeding ten is twice a prime. -/
def H2 : Prop := ∀ t : ℕ, 10 < t → spec t → ¬ t.Prime → ∃ p : ℕ, p.Prime ∧ t = 2*p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326929.main := by
  intro h1 h2 t hlarge hterm
  by_cases ht : t.Prime
  · obtain ⟨a, ha, he⟩ := prime_case hlarge ht hterm
    exact ⟨a, ha, Or.inl he⟩
  · obtain ⟨p, hp, rfl⟩ := h2 t hlarge hterm ht
    obtain ⟨a, h⟩ := h1 p hp hlarge hterm
    have hmod (n : ℕ) : 10^n % 9 = 1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have hm := hmod a
    have htag : 3*((10^a-1)/9)+10^a-2 = p := by omega
    exact ⟨a, by simpa [inA, htag] using hp, Or.inr (by omega)⟩

end OMA.R_oeis_a326929_R1
