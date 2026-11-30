import OMAStatements.S_oeis_a275678

namespace OMA.R_oeis_a275678_R2

open OMA.S_oeis_a275678

/-- The nonexceptional direction of Legendre's three-square theorem. -/
def H1 : Prop := ∀ m : ℕ, (¬∃ s t : ℕ, m = 4^s * (8*t+7)) →
  ∃ u v w : ℕ, u^2 + v^2 + w^2 = m

/-- What remains at indices 4m+1 when m has Legendre's exceptional shape. -/
def H2 : Prop := ∀ s t : ℕ, ∃ k x y w : ℕ, x ≤ y ∧
  4^k * (1 + 4*x^2 + y^2) + w*(w+1) = 4^s * (8*t+7)

/-- The two odd squares at an index 4m+3 give two oblong numbers. -/
def H3 : Prop := ∀ m : ℕ, ∃ x u v : ℕ, x ≤ 2*u+1 ∧
  x^2 + u*(u+1) + v*(v+1) = m

/-- Multiplying an index by four gives a bijection, even at index zero. -/
theorem scale_four (n : ℕ) : a (4*n) = a n := by
  symm
  unfold a
  apply Set.ncard_congr (fun t _ => (t.1+1, t.2.1, t.2.2.1, 2*t.2.2.2))
  · rintro ⟨k,x,y,z⟩ ⟨hxy,h⟩
    change 4^k * (1 + 4*x^2 + y^2) + z^2 = n at h
    refine ⟨hxy, ?_⟩
    change 4^(k+1) * (1 + 4*x^2 + y^2) + (2*z)^2 = 4*n
    rw [h.symm,pow_succ]
    ring
  · rintro ⟨k,x,y,z⟩ ⟨l,u,v,w⟩ _ _ h
    simpa using h
  · rintro ⟨k,x,y,z⟩ ⟨hxy,h⟩
    change 4^k * (1 + 4*x^2 + y^2) + z^2 = 4*n at h
    cases k with
    | zero =>
      simp only [pow_zero, one_mul] at h
      obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' y <;>
        obtain ⟨v, rfl | rfl⟩ := Nat.even_or_odd' z <;> ring_nf at h <;> omega
    | succ k =>
      rw [pow_succ] at h
      obtain ⟨w,rfl | rfl⟩ := Nat.even_or_odd' z
      · refine ⟨(k,x,y,w), ⟨hxy, ?_⟩, rfl⟩
        change 4^k * (1 + 4*x^2 + y^2) + w^2 = n
        nlinarith only [h]
      · ring_nf at h
        omega

theorem finite_quadruples (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | t.2.1 ≤ t.2.2.1 ∧
      4^t.1 * (1 + 4*t.2.1^2 + t.2.2.1^2) + t.2.2.2^2 = n}.Finite := by
  apply (Set.finite_Iic (n, n, n, n)).subset
  rintro ⟨k, x, y, z⟩ ⟨hxy, heq⟩
  change x ≤ y at hxy
  change 4^k * (1 + 4*x^2 + y^2) + z^2 = n at heq
  change k ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  have hk : k < 4^k := Nat.lt_pow_self (by decide)
  have hp : 0 < 4^k := by positivity
  have hbase : 1 + 4*x^2 + y^2 ≤ 4^k * (1 + 4*x^2 + y^2) := Nat.le_mul_of_pos_left _ hp
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  have hz := Nat.le_self_pow (by decide : 2 ≠ 0) z
  have hpow : 4^k ≤ 4^k * (1 + 4*x^2 + y^2) := Nat.le_mul_of_pos_right _ (by positivity)
  omega

theorem twice_mod_four (m : ℕ) (h : ∃ a b c : ℕ, a^2 + b^2 + c^2 = 4*m+1) :
    ∃ x y z : ℕ, x ≤ y ∧ 1 + 4*x^2 + y^2 + z^2 = 4*m+2 := by
  obtain ⟨a, b, c, hs⟩ := h
  have square_mod (n : ℕ) : n^2 % 4 = n % 2 := by
    rw [Nat.pow_mod]
    have : n % 2 = (n % 4) % 2 := by omega
    rw [this]
    have : n % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases n % 4 <;> decide
  have pair : (a % 2 = 0 ∧ b % 2 = 0) ∨ (a % 2 = 0 ∧ c % 2 = 0) ∨
      (b % 2 = 0 ∧ c % 2 = 0) := by
    have ha := square_mod a
    have hb := square_mod b
    have hc := square_mod c
    omega
  have build (u v w : ℕ) (hu : u % 2 = 0) (hv : v % 2 = 0)
      (hsum : u^2 + v^2 + w^2 = 4*m+1) :
      ∃ x y z : ℕ, x ≤ y ∧ 1 + 4*x^2 + y^2 + z^2 = 4*m+2 := by
    by_cases huv : u ≤ v
    · refine ⟨u / 2, v, w, by omega, ?_⟩
      have he : u = 2 * (u / 2) := by omega
      nlinarith only [hsum, congrArg (fun t : ℕ => t^2) he]
    · refine ⟨v / 2, u, w, by omega, ?_⟩
      have he : v = 2 * (v / 2) := by omega
      nlinarith only [hsum, congrArg (fun t : ℕ => t^2) he]
  rcases pair with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
  · exact build a b c ha hb hs
  · exact build a c b ha hc (by omega)
  · exact build b c a hb hc (by omega)

theorem positive_of_witness {n k x y z : ℕ} (hxy : x ≤ y)
    (h : 4^k * (1 + 4*x^2 + y^2) + z^2 = n) : 0 < a n :=
  (Set.ncard_pos (finite_quadruples n)).mpr ⟨(k,x,y,z), hxy, h⟩

/-- Every index congruent to one modulo four lies outside the exceptional set. -/
theorem regular (m : ℕ) : ¬∃ s t : ℕ, 4*m+1 = 4^s * (8*t+7) := by
  rintro ⟨s,t,h⟩
  cases s with
  | zero => simp only [pow_zero, one_mul] at h; omega
  | succ s => rw [pow_succ] at h; ring_nf at h; omega

/-- A three-square representation of m provides one of 4m+1 at exponent zero. -/
theorem one_of_squares {m a b c : ℕ} (h : a^2+b^2+c^2=m) :
    0 < OMA.S_oeis_a275678.a (4*m+1) := by
  by_cases hab : a ≤ b
  · apply positive_of_witness (k := 0) (x := a) (y := 2*b) (z := 2*c) (by omega)
    simp only [pow_zero, one_mul]
    nlinarith only [h]
  · apply positive_of_witness (k := 0) (x := b) (y := 2*a) (z := 2*c) (by omega)
    simp only [pow_zero, one_mul]
    nlinarith only [h]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a275678.main := by
  intro three exceptional oddPair n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    obtain ⟨m, rfl | rfl | rfl | rfl⟩ : ∃ m, n=4*m ∨ n=4*m+1 ∨ n=4*m+2 ∨ n=4*m+3 := by
      exact ⟨n/4, by omega⟩
    · rw [scale_four]
      exact ih m (by omega) (by omega)
    · by_cases hex : ∃ s t : ℕ, m = 4^s*(8*t+7)
      · obtain ⟨s,t,hm⟩ := hex
        obtain ⟨k,x,y,w,hxy,h⟩ := exceptional s t
        apply positive_of_witness (k := k+1) (z := 2*w+1) hxy
        rw [pow_succ, hm, ← h]
        ring
      · obtain ⟨u,v,w,h⟩ := three m hex
        exact one_of_squares h
    · obtain ⟨x,y,z,hxy,h⟩ := twice_mod_four m (three _ (regular m))
      exact positive_of_witness (k := 0) hxy (by simpa using h)
    · obtain ⟨x,u,v,hxu,h⟩ := oddPair m
      apply positive_of_witness (k := 0) (z := 2*v+1) hxu
      simp only [pow_zero, one_mul]
      nlinarith only [h]

end OMA.R_oeis_a275678_R2
