import OMAStatements.S_mo_225781

/-!
Proof for MO 225781. Fix a zero `P = (p, q, r)` of the form with `p != 0`. For a zero `X`,
the line through `P` and `X` meets the plane `x = 0` in `(0, u, v)`, and
`Z(u, v) = F(0, u, v) P - B(P, (0, u, v)) (0, u, v)` is a multiple `mu X`; with `(u, v)` coprime,
`mu` divides the fixed nonzero integer `p F(0, -b, a)` where `B(P, (0, u, v)) = a u + b v`.
For each `mu` and each residue class of `(u, v)` mod `mu`, a change of variables of determinant
`mu` turns `Z / mu` into an integer recipe; there are finitely many such classes.
-/

namespace OMA.P225781

def F3 (A B x y z : ℤ) : ℤ := A * (x ^ 2 + y ^ 2 + z ^ 2) - B * (y * z + z * x + x * y)
def F0 (A B u v : ℤ) : ℤ := A * (u ^ 2 + v ^ 2) - B * u * v
def la (A B p q r : ℤ) : ℤ := 2 * A * q - B * p - B * r
def lb (A B p q r : ℤ) : ℤ := 2 * A * r - B * p - B * q
def ell (A B p q r u v : ℤ) : ℤ := la A B p q r * u + lb A B p q r * v
def Z1 (A B p q r u v : ℤ) : ℤ := p * F0 A B u v
def Z2 (A B p q r u v : ℤ) : ℤ := q * F0 A B u v - ell A B p q r u v * u
def Z3 (A B p q r u v : ℤ) : ℤ := r * F0 A B u v - ell A B p q r u v * v

theorem zero_id (A B p q r u v : ℤ) :
    F3 A B (Z1 A B p q r u v) (Z2 A B p q r u v) (Z3 A B p q r u v)
      = F0 A B u v ^ 2 * F3 A B p q r := by
  unfold F3 Z1 Z2 Z3 ell la lb F0; ring

theorem repr_id (A B p q r x y z : ℤ) (hP : F3 A B p q r = 0) (hX : F3 A B x y z = 0) :
    Z1 A B p q r (p * y - q * x) (p * z - r * x) = -p * ell A B p q r (p * y - q * x) (p * z - r * x) * x ∧
    Z2 A B p q r (p * y - q * x) (p * z - r * x) = -p * ell A B p q r (p * y - q * x) (p * z - r * x) * y ∧
    Z3 A B p q r (p * y - q * x) (p * z - r * x) = -p * ell A B p q r (p * y - q * x) (p * z - r * x) * z := by
  unfold F3 at hP hX
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Z1, Z2, Z3, ell, la, lb, F0]
  · linear_combination p * (p ^ 2 * hX - x ^ 2 * hP)
  · linear_combination q * (p ^ 2 * hX - x ^ 2 * hP)
  · linear_combination r * (p ^ 2 * hX - x ^ 2 * hP)

theorem noIso (A B p q r u v : ℤ) (hA : 0 < A) (hAB : A < B) (hP : F3 A B p q r = 0)
    (hp : p ≠ 0) (hl : ell A B p q r u v = 0) (hF : F0 A B u v = 0) : u = 0 ∧ v = 0 := by
  unfold F3 at hP
  unfold ell la lb at hl
  unfold F0 at hF
  set σ := p + q + r with hσ
  set τ := u + v with hτ
  have hN : (2 * A + B) * ((τ * p) ^ 2 + (τ * q - σ * u) ^ 2 + (τ * r - σ * v) ^ 2) = 0 := by
    rw [hσ, hτ]
    linear_combination 2 * (u + v) ^ 2 * hP - 2 * (u + v) * (p + q + r) * hl
      + 2 * (p + q + r) ^ 2 * hF
  have hpos : 0 < 2 * A + B := by linarith
  have hN' : (τ * p) ^ 2 + (τ * q - σ * u) ^ 2 + (τ * r - σ * v) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hN with h | h
    · linarith
    · exact h
  have h1 : τ * p = 0 := by nlinarith [sq_nonneg (τ * p), sq_nonneg (τ * q - σ * u), sq_nonneg (τ * r - σ * v)]
  have h2 : τ * q - σ * u = 0 := by nlinarith [sq_nonneg (τ * p), sq_nonneg (τ * q - σ * u), sq_nonneg (τ * r - σ * v)]
  have h3 : τ * r - σ * v = 0 := by nlinarith [sq_nonneg (τ * p), sq_nonneg (τ * q - σ * u), sq_nonneg (τ * r - σ * v)]
  have hτ0 : τ = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h hp
  have hσ0 : σ ≠ 0 := by
    intro h0
    have : (2 * A + B) * (p ^ 2 + q ^ 2 + r ^ 2) = 0 := by
      have h0' : p + q + r = 0 := by rw [← hσ]; exact h0
      linear_combination 2 * hP + B * (p + q + r) * h0'
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · apply hp; nlinarith [sq_nonneg p, sq_nonneg q, sq_nonneg r]
  rw [hτ0, zero_mul, zero_sub, neg_eq_zero] at h2 h3
  exact ⟨(mul_eq_zero.1 h2).resolve_left hσ0, (mul_eq_zero.1 h3).resolve_left hσ0⟩

theorem ab_ne (A B p q r : ℤ) (hA : 0 < A) (hAB : A < B) (hP : F3 A B p q r = 0)
    (hp : p ≠ 0) : ¬ (la A B p q r = 0 ∧ lb A B p q r = 0) := by
  rintro ⟨ha, hb⟩
  unfold F3 at hP
  unfold la at ha
  unfold lb at hb
  have hqr : (2 * A + B) * (q - r) = 0 := by linear_combination ha - hb
  have hqr' : q = r := by
    rcases mul_eq_zero.1 hqr with h | h
    · linarith
    · linarith
  subst hqr'
  have h0 : p * (2 * (A * p - B * q)) = 0 := by linear_combination 2 * hP - q * ha - q * hb
  have h1 : A * p - B * q = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hp
    · linarith
  have h2 : ((2 * A + B) * (A - B)) * q = 0 := by linear_combination A * ha + B * h1
  have hq : q = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · linarith
      · linarith
    · exact h
  subst hq
  apply hp
  rcases mul_eq_zero.1 (show A * p = 0 by linarith) with h | h
  · linarith
  · exact h

theorem dvd_of_prim (x y z k j : ℤ)
    (hprim : ∀ d : ℕ, (d : ℤ) ∣ x → (d : ℤ) ∣ y → (d : ℤ) ∣ z → d = 1)
    (h1 : k ∣ j * x) (h2 : k ∣ j * y) (h3 : k ∣ j * z) : k ∣ j := by
  set g1 : ℤ := (Int.gcd x y : ℤ) with hg1
  have hg : Int.gcd g1 z = 1 := by
    apply hprim
    · exact (Int.gcd_dvd_left _ _).trans (by rw [hg1]; exact Int.gcd_dvd_left _ _)
    · exact (Int.gcd_dvd_left _ _).trans (by rw [hg1]; exact Int.gcd_dvd_right _ _)
    · exact Int.gcd_dvd_right _ _
  have e1 := Int.gcd_eq_gcd_ab x y
  have e2 := Int.gcd_eq_gcd_ab g1 z
  rw [hg, Nat.cast_one] at e2
  rw [← hg1] at e1
  have : j = (j * x) * (Int.gcdA x y * Int.gcdA g1 z) + (j * y) * (Int.gcdB x y * Int.gcdA g1 z)
      + (j * z) * Int.gcdB g1 z := by
    linear_combination j * e2 + j * Int.gcdA g1 z * e1
  rw [this]
  exact ((h1.mul_right _).add (h2.mul_right _)).add (h3.mul_right _)

theorem Zhom (A B p q r u v g : ℤ) :
    Z1 A B p q r (u * g) (v * g) = g ^ 2 * Z1 A B p q r u v ∧
    Z2 A B p q r (u * g) (v * g) = g ^ 2 * Z2 A B p q r u v ∧
    Z3 A B p q r (u * g) (v * g) = g ^ 2 * Z3 A B p q r u v ∧
    ell A B p q r (u * g) (v * g) = g * ell A B p q r u v := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Z1, Z2, Z3, ell, F0] <;> ring

theorem exists_param (A B p q r : ℤ) (hA : 0 < A) (hAB : A < B) (hP : F3 A B p q r = 0)
    (hp : p ≠ 0) (x y z : ℤ) (hX : F3 A B x y z = 0)
    (hprim : ∀ d : ℕ, (d : ℤ) ∣ x → (d : ℤ) ∣ y → (d : ℤ) ∣ z → d = 1) :
    ∃ u v μ : ℤ, Int.gcd u v = 1 ∧ μ ≠ 0 ∧ Z1 A B p q r u v = μ * x ∧
      Z2 A B p q r u v = μ * y ∧ Z3 A B p q r u v = μ * z := by
  obtain ⟨h1, h2, h3⟩ := repr_id A B p q r x y z hP hX
  have key : ∃ u v k j : ℤ, Int.gcd u v = 1 ∧ k ≠ 0 ∧ j ≠ 0 ∧ k * Z1 A B p q r u v = j * x ∧
      k * Z2 A B p q r u v = j * y ∧ k * Z3 A B p q r u v = j * z := by
    by_cases hd : Int.gcd (p * y - q * x) (p * z - r * x) = 0
    · rw [Int.gcd_eq_zero_iff] at hd
      obtain ⟨hu', hv'⟩ := hd
      have hx : x ≠ 0 := by
        intro hx0
        subst hx0
        have hy : y = 0 := by
          rcases mul_eq_zero.1 (show p * y = 0 by linarith) with h | h
          · exact absurd h hp
          · exact h
        have hz : z = 0 := by
          rcases mul_eq_zero.1 (show p * z = 0 by linarith) with h | h
          · exact absurd h hp
          · exact h
        subst hy hz
        have := hprim 2 (dvd_zero _) (dvd_zero _) (dvd_zero _)
        omega
      have hab := ab_ne A B p q r hA hAB hP hp
      have hpos : 0 < Int.gcd (-lb A B p q r) (la A B p q r) := by
        rw [Int.gcd_pos_iff]
        by_contra hcon
        push Not at hcon
        exact hab ⟨hcon.2, by simpa using hcon.1⟩
      obtain ⟨g, u, v, hg, huv, hu, hv⟩ := Int.exists_gcd_one' hpos
      have hell : ell A B p q r u v = 0 := by
        have : (g : ℤ) * ell A B p q r u v = 0 := by
          simp only [ell]
          linear_combination (-la A B p q r) * hu + (-lb A B p q r) * hv
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (by exact_mod_cast hg.ne')
        · exact h
      have hF : F0 A B u v ≠ 0 := by
        intro hF
        obtain ⟨hu0, hv0⟩ := noIso A B p q r u v hA hAB hP hp hell hF
        subst hu0 hv0
        simp at huv
      refine ⟨u, v, x, F0 A B u v * p, huv, hx, mul_ne_zero hF hp, ?_, ?_, ?_⟩
      · simp only [Z1]; ring
      · simp only [Z2, hell]; linear_combination (-(F0 A B u v)) * hu'
      · simp only [Z3, hell]; linear_combination (-(F0 A B u v)) * hv'
    · have hpos : 0 < Int.gcd (p * y - q * x) (p * z - r * x) := Nat.pos_of_ne_zero hd
      obtain ⟨g, u, v, hg, huv, hu, hv⟩ := Int.exists_gcd_one' hpos
      have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
      obtain ⟨k1, k2, k3, k4⟩ := Zhom A B p q r u v g
      rw [hu, hv, k1, k4] at h1
      rw [hu, hv, k2, k4] at h2
      rw [hu, hv, k3, k4] at h3
      have c1 : (g : ℤ) * Z1 A B p q r u v = -p * ell A B p q r u v * x := by
        apply mul_left_cancel₀ hg0; linear_combination h1
      have c2 : (g : ℤ) * Z2 A B p q r u v = -p * ell A B p q r u v * y := by
        apply mul_left_cancel₀ hg0; linear_combination h2
      have c3 : (g : ℤ) * Z3 A B p q r u v = -p * ell A B p q r u v * z := by
        apply mul_left_cancel₀ hg0; linear_combination h3
      have hl : ell A B p q r u v ≠ 0 := by
        intro hl
        rw [hl] at c1
        have hF : F0 A B u v = 0 := by
          simp only [Z1] at c1
          have : (g : ℤ) * p * F0 A B u v = 0 := by linear_combination c1
          rcases mul_eq_zero.1 this with h | h
          · rcases mul_eq_zero.1 h with h' | h'
            · exact absurd h' hg0
            · exact absurd h' hp
          · exact h
        obtain ⟨hu0, hv0⟩ := noIso A B p q r u v hA hAB hP hp hl hF
        subst hu0 hv0
        simp at huv
      refine ⟨u, v, g, -p * ell A B p q r u v, huv, hg0, ?_, c1, c2, c3⟩
      exact mul_ne_zero (neg_ne_zero.2 hp) hl
  obtain ⟨u, v, k, j, huv, hk, hj, e1, e2, e3⟩ := key
  have hkj : k ∣ j := dvd_of_prim x y z k j hprim ⟨_, e1.symm⟩ ⟨_, e2.symm⟩ ⟨_, e3.symm⟩
  obtain ⟨μ, hμ⟩ := hkj
  subst hμ
  refine ⟨u, v, μ, huv, ?_, ?_, ?_, ?_⟩
  · rintro rfl; simp at hj
  · apply mul_left_cancel₀ hk; linear_combination e1
  · apply mul_left_cancel₀ hk; linear_combination e2
  · apply mul_left_cancel₀ hk; linear_combination e3

theorem mu_dvd (A B p q r u v μ : ℤ) (huv : Int.gcd u v = 1)
    (d1 : μ ∣ Z1 A B p q r u v) (d2 : μ ∣ Z2 A B p q r u v) (d3 : μ ∣ Z3 A B p q r u v) :
    μ ∣ p * F0 A B (-lb A B p q r) (la A B p q r) := by
  have hc : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr huv
  obtain ⟨s, t, hst⟩ := hc
  have hpl : μ ∣ p * ell A B p q r u v := by
    have : p * ell A B p q r u v = s * (q * Z1 A B p q r u v - p * Z2 A B p q r u v)
        + t * (r * Z1 A B p q r u v - p * Z3 A B p q r u v) := by
      simp only [Z1, Z2, Z3]
      linear_combination (-(p * ell A B p q r u v)) * hst
    rw [this]
    exact ((d1.mul_left _).sub (d2.mul_left _)).mul_left _ |>.add
      (((d1.mul_left _).sub (d3.mul_left _)).mul_left _)
  have hv2 : μ ∣ p * v ^ 2 * F0 A B (-lb A B p q r) (la A B p q r) := by
    have : p * v ^ 2 * F0 A B (-lb A B p q r) (la A B p q r) =
        la A B p q r ^ 2 * Z1 A B p q r u v - p * ell A B p q r u v *
          (A * ell A B p q r u v - 2 * A * lb A B p q r * v - B * la A B p q r * v) := by
      simp only [Z1, ell, F0]; ring
    rw [this]
    exact (d1.mul_left _).sub (hpl.mul_right _)
  have hu2 : μ ∣ p * u ^ 2 * F0 A B (-lb A B p q r) (la A B p q r) := by
    have : p * u ^ 2 * F0 A B (-lb A B p q r) (la A B p q r) =
        lb A B p q r ^ 2 * Z1 A B p q r u v - p * ell A B p q r u v *
          (-B * lb A B p q r * u + A * ell A B p q r u v - 2 * A * la A B p q r * u) := by
      simp only [Z1, ell, F0]; ring
    rw [this]
    exact (d1.mul_left _).sub (hpl.mul_right _)
  have hc2 : IsCoprime (u ^ 2) (v ^ 2) := (show IsCoprime u v from ⟨s, t, hst⟩).pow
  obtain ⟨s', t', hst'⟩ := hc2
  have : p * F0 A B (-lb A B p q r) (la A B p q r) =
      s' * (p * u ^ 2 * F0 A B (-lb A B p q r) (la A B p q r))
      + t' * (p * v ^ 2 * F0 A B (-lb A B p q r) (la A B p q r)) := by
    linear_combination (-(p * F0 A B (-lb A B p q r) (la A B p q r))) * hst'
  rw [this]
  exact (hu2.mul_left _).add (hv2.mul_left _)

theorem entry_id (Q : ℤ → ℤ → ℤ) (k0 k1 k2 : ℤ)
    (hQ : ∀ u v, Q u v = k0 * u ^ 2 + k1 * u * v + k2 * v ^ 2) (μ u1 v1 x1 y1 a b : ℤ)
    (hμ : μ ≠ 0) (hd : μ ∣ Q u1 v1) :
    μ * (Q u1 v1 / μ * a ^ 2 + (Q (u1 + x1) (v1 + y1) - Q u1 v1 - Q x1 y1) * (a * b)
      + μ * Q x1 y1 * b ^ 2) = Q (u1 * a + μ * x1 * b) (v1 * a + μ * y1 * b) := by
  obtain ⟨c, hc⟩ := hd
  rw [hc, Int.mul_ediv_cancel_left _ hμ]
  rw [hQ] at hc
  rw [hQ, hQ, hQ]
  linear_combination (μ * a * b - a ^ 2) * hc

theorem Z1_form (A B p q r : ℤ) : ∀ u v, Z1 A B p q r u v =
    (p * A) * u ^ 2 + (-p * B) * u * v + (p * A) * v ^ 2 := by
  intro u v; simp only [Z1, F0]; ring
theorem Z2_form (A B p q r : ℤ) : ∀ u v, Z2 A B p q r u v =
    (q * A - la A B p q r) * u ^ 2 + (-q * B - lb A B p q r) * u * v + (q * A) * v ^ 2 := by
  intro u v; simp only [Z2, F0, ell]; ring
theorem Z3_form (A B p q r : ℤ) : ∀ u v, Z3 A B p q r u v =
    (r * A) * u ^ 2 + (-r * B - la A B p q r) * u * v + (r * A - lb A B p q r) * v ^ 2 := by
  intro u v; simp only [Z3, F0, ell]; ring

/-- The recipe attached to `μ` and a unimodular matrix with first column `(u1, v1)` and second
column `(x1, y1)`: it is `Z ∘ M / μ` where `M (a, b) = (u1 a + μ x1 b, v1 a + μ y1 b)`. -/
def Rec (A B p q r μ u1 v1 x1 y1 : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![
    ![Z1 A B p q r u1 v1 / μ,
      Z1 A B p q r (u1 + x1) (v1 + y1) - Z1 A B p q r u1 v1 - Z1 A B p q r x1 y1,
      μ * Z1 A B p q r x1 y1],
    ![Z2 A B p q r u1 v1 / μ,
      Z2 A B p q r (u1 + x1) (v1 + y1) - Z2 A B p q r u1 v1 - Z2 A B p q r x1 y1,
      μ * Z2 A B p q r x1 y1],
    ![Z3 A B p q r u1 v1 / μ,
      Z3 A B p q r (u1 + x1) (v1 + y1) - Z3 A B p q r u1 v1 - Z3 A B p q r x1 y1,
      μ * Z3 A B p q r x1 y1]]

theorem rec_apply (A B p q r μ u1 v1 x1 y1 a b : ℤ) (hμ : μ ≠ 0)
    (d1 : μ ∣ Z1 A B p q r u1 v1) (d2 : μ ∣ Z2 A B p q r u1 v1) (d3 : μ ∣ Z3 A B p q r u1 v1) :
    μ * Matrix.mulVec (Rec A B p q r μ u1 v1 x1 y1) (OMA.S_mo_225781.quadVec a b) 0
        = Z1 A B p q r (u1 * a + μ * x1 * b) (v1 * a + μ * y1 * b) ∧
    μ * Matrix.mulVec (Rec A B p q r μ u1 v1 x1 y1) (OMA.S_mo_225781.quadVec a b) 1
        = Z2 A B p q r (u1 * a + μ * x1 * b) (v1 * a + μ * y1 * b) ∧
    μ * Matrix.mulVec (Rec A B p q r μ u1 v1 x1 y1) (OMA.S_mo_225781.quadVec a b) 2
        = Z3 A B p q r (u1 * a + μ * x1 * b) (v1 * a + μ * y1 * b) := by
  have key : ∀ i : Fin 3, Matrix.mulVec (Rec A B p q r μ u1 v1 x1 y1)
      (OMA.S_mo_225781.quadVec a b) i = Rec A B p q r μ u1 v1 x1 y1 i 0 * a ^ 2
        + Rec A B p q r μ u1 v1 x1 y1 i 1 * (a * b) + Rec A B p q r μ u1 v1 x1 y1 i 2 * b ^ 2 := by
    intro i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, OMA.S_mo_225781.quadVec]
  refine ⟨?_, ?_, ?_⟩
  · rw [key, ← entry_id _ _ _ _ (Z1_form A B p q r) μ u1 v1 x1 y1 a b hμ d1]; rfl
  · rw [key, ← entry_id _ _ _ _ (Z2_form A B p q r) μ u1 v1 x1 y1 a b hμ d2]; rfl
  · rw [key, ← entry_id _ _ _ _ (Z3_form A B p q r) μ u1 v1 x1 y1 a b hμ d3]; rfl

theorem form_eq (A B : ℤ) (X : Fin 3 → ℤ) :
    OMA.S_mo_225781.form A B X = F3 A B (X 0) (X 1) (X 2) := rfl

def Good (A B p q r : ℤ) (i : ℤ × ℤ × ℤ) (w : ℤ × ℤ × ℤ × ℤ) : Prop :=
  i.1 ≠ 0 ∧ w.1 ≡ i.2.1 [ZMOD i.1] ∧ w.2.1 ≡ i.2.2 [ZMOD i.1] ∧
  w.1 * w.2.2.2 - w.2.1 * w.2.2.1 = 1 ∧
  i.1 ∣ Z1 A B p q r w.1 w.2.1 ∧ i.1 ∣ Z2 A B p q r w.1 w.2.1 ∧ i.1 ∣ Z3 A B p q r w.1 w.2.1

theorem rec_solution (A B p q r μ u1 v1 x1 y1 : ℤ) (hP : F3 A B p q r = 0) (hμ : μ ≠ 0)
    (d1 : μ ∣ Z1 A B p q r u1 v1) (d2 : μ ∣ Z2 A B p q r u1 v1) (d3 : μ ∣ Z3 A B p q r u1 v1)
    (a b : ℤ) :
    OMA.S_mo_225781.form A B
      (Matrix.mulVec (Rec A B p q r μ u1 v1 x1 y1) (OMA.S_mo_225781.quadVec a b)) = 0 := by
  obtain ⟨e0, e1, e2⟩ := rec_apply A B p q r μ u1 v1 x1 y1 a b hμ d1 d2 d3
  rw [form_eq]
  set Y := Matrix.mulVec (Rec A B p q r μ u1 v1 x1 y1) (OMA.S_mo_225781.quadVec a b)
  have h := zero_id A B p q r (u1 * a + μ * x1 * b) (v1 * a + μ * y1 * b)
  rw [← e0, ← e1, ← e2, hP, mul_zero] at h
  have : μ ^ 2 * F3 A B (Y 0) (Y 1) (Y 2) = 0 := by rw [← h]; unfold F3; ring
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h') hμ
  · exact h'

theorem core (A B p q r : ℤ) (hA : 0 < A) (hAB : A < B) (hP : F3 A B p q r = 0) (hp : p ≠ 0) :
    ∃ Rs : Finset (Matrix (Fin 3) (Fin 3) ℤ),
      (∀ R ∈ Rs, ∀ u v : ℤ,
        OMA.S_mo_225781.form A B (Matrix.mulVec R (OMA.S_mo_225781.quadVec u v)) = 0) ∧
      ∀ X : Fin 3 → ℤ, OMA.S_mo_225781.form A B X = 0 → OMA.S_mo_225781.IsPrimitive X →
        ∃ R ∈ Rs, ∃ u v : ℤ, Int.gcd u v = 1 ∧
          Matrix.mulVec R (OMA.S_mo_225781.quadVec u v) = X := by
  classical
  set D := p * F0 A B (-lb A B p q r) (la A B p q r) with hD
  have hD0 : D ≠ 0 := by
    apply mul_ne_zero hp
    intro h
    have hl : ell A B p q r (-lb A B p q r) (la A B p q r) = 0 := by simp only [ell]; ring
    obtain ⟨h1, h2⟩ := noIso A B p q r _ _ hA hAB hP hp hl h
    exact ab_ne A B p q r hA hAB hP hp ⟨h2, by simpa using h1⟩
  set N : ℤ := (D.natAbs : ℤ) with hN
  let I : Finset (ℤ × ℤ × ℤ) := Finset.Icc (-N) N ×ˢ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N)
  let f : ℤ × ℤ × ℤ → Matrix (Fin 3) (Fin 3) ℤ := fun i =>
    if h : ∃ w, Good A B p q r i w then
      Rec A B p q r i.1 (Classical.choose h).1 (Classical.choose h).2.1
        (Classical.choose h).2.2.1 (Classical.choose h).2.2.2
    else 0
  refine ⟨(I.filter (fun i => ∃ w, Good A B p q r i w)).image f, ?_, ?_⟩
  · intro R hR u v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hR
    have hex := (Finset.mem_filter.1 hi).2
    simp only [f, dif_pos hex]
    obtain ⟨hμ, -, -, -, d1, d2, d3⟩ := Classical.choose_spec hex
    exact rec_solution A B p q r _ _ _ _ _ hP hμ d1 d2 d3 u v
  · intro X hX hprim
    rw [form_eq] at hX
    obtain ⟨u, v, μ, huv, hμ, e1, e2, e3⟩ :=
      exists_param A B p q r hA hAB hP hp (X 0) (X 1) (X 2) hX hprim
    have hμD : μ ∣ D := mu_dvd A B p q r u v μ huv ⟨_, e1⟩ ⟨_, e2⟩ ⟨_, e3⟩
    have hbound : μ.natAbs ≤ D.natAbs := Int.natAbs_le_of_dvd_ne_zero hμD hD0
    have habs : |μ| ≤ N := by
      rw [Int.abs_eq_natAbs, hN]; exact_mod_cast hbound
    obtain ⟨hlo, hhi⟩ := abs_le.1 habs
    have hc : IsCoprime u v := Int.isCoprime_iff_gcd_eq_one.mpr huv
    obtain ⟨s, t, hst⟩ := hc
    set i : ℤ × ℤ × ℤ := (μ, u % μ, v % μ) with hi
    have hgood : ∃ w, Good A B p q r i w :=
      ⟨(u, v, -t, s), hμ, (Int.mod_modEq u μ).symm, (Int.mod_modEq v μ).symm,
        by linear_combination hst, ⟨_, e1⟩, ⟨_, e2⟩, ⟨_, e3⟩⟩
    have hiI : i ∈ I.filter (fun i => ∃ w, Good A B p q r i w) := by
      refine Finset.mem_filter.2 ⟨?_, hgood⟩
      have r1 := Int.emod_nonneg u hμ
      have r2 := Int.emod_lt u hμ
      have r3 := Int.emod_nonneg v hμ
      have r4 := Int.emod_lt v hμ
      have r5 : (μ.natAbs : ℤ) ≤ N := by rw [hN]; exact_mod_cast hbound
      simp only [I, Finset.mem_product, Finset.mem_Icc, hi]
      refine ⟨⟨hlo, hhi⟩, ⟨r1, by linarith⟩, ⟨r3, by linarith⟩⟩
    refine ⟨f i, Finset.mem_image_of_mem f hiI, ?_⟩
    simp only [f, dif_pos hgood]
    obtain ⟨-, m1, m2, hdet, d1, d2, d3⟩ := Classical.choose_spec hgood
    set w := Classical.choose hgood with hw
    have m1' : w.1 ≡ u [ZMOD μ] := m1.trans (Int.mod_modEq u μ)
    have m2' : w.2.1 ≡ v [ZMOD μ] := m2.trans (Int.mod_modEq v μ)
    have du : μ ∣ w.1 - u := m1'.symm.dvd
    have dv : μ ∣ w.2.1 - v := m2'.symm.dvd
    obtain ⟨b', hb'⟩ : μ ∣ w.1 * v - w.2.1 * u := by
      have : w.1 * v - w.2.1 * u = (w.1 - u) * v - (w.2.1 - v) * u := by ring
      rw [this]; exact (du.mul_right _).sub (dv.mul_right _)
    set a' := w.2.2.2 * u - w.2.2.1 * v with ha'
    have hu' : w.1 * a' + μ * w.2.2.1 * b' = u := by
      rw [ha']; linear_combination (-w.2.2.1) * hb' + u * hdet
    have hv' : w.2.1 * a' + μ * w.2.2.2 * b' = v := by
      rw [ha']; linear_combination (-w.2.2.2) * hb' + v * hdet
    obtain ⟨k0, k1, k2⟩ := rec_apply A B p q r μ w.1 w.2.1 w.2.2.1 w.2.2.2 a' b' hμ d1 d2 d3
    rw [hu', hv'] at k0 k1 k2
    refine ⟨a', b', ?_, ?_⟩
    · apply Int.isCoprime_iff_gcd_eq_one.mp
      refine ⟨s * w.1 + t * w.2.1, s * μ * w.2.2.1 + t * μ * w.2.2.2, ?_⟩
      rw [← hu', ← hv'] at hst
      linear_combination hst
    · have g0 : Matrix.mulVec (Rec A B p q r μ w.1 w.2.1 w.2.2.1 w.2.2.2)
          (OMA.S_mo_225781.quadVec a' b') 0 = X 0 := by
        apply mul_left_cancel₀ hμ; rw [k0, e1]
      have g1 : Matrix.mulVec (Rec A B p q r μ w.1 w.2.1 w.2.2.1 w.2.2.2)
          (OMA.S_mo_225781.quadVec a' b') 1 = X 1 := by
        apply mul_left_cancel₀ hμ; rw [k1, e2]
      have g2 : Matrix.mulVec (Rec A B p q r μ w.1 w.2.1 w.2.2.1 w.2.2.2)
          (OMA.S_mo_225781.quadVec a' b') 2 = X 2 := by
        apply mul_left_cancel₀ hμ; rw [k2, e3]
      funext k
      fin_cases k
      · exact g0
      · exact g1
      · exact g2

end OMA.P225781

theorem OMA.solution : type_of% @OMA.S_mo_225781.main := by
  intro A B hA hAB _ _ _
  by_cases hex : ∃ p q r : ℤ, p ≠ 0 ∧ OMA.P225781.F3 A B p q r = 0
  · obtain ⟨p, q, r, hp, hP⟩ := hex
    exact OMA.P225781.core A B p q r hA hAB hP hp
  · refine ⟨∅, by simp, ?_⟩
    intro X hX hprim
    exfalso
    push Not at hex
    rw [OMA.P225781.form_eq] at hX
    have h0 : X 0 = 0 := by
      by_contra h; exact hex _ _ _ h hX
    have h1 : X 1 = 0 := by
      by_contra h
      exact hex (X 1) (X 0) (X 2) h (by unfold OMA.P225781.F3 at hX ⊢; linear_combination hX)
    have h2 : X 2 = 0 := by
      by_contra h
      exact hex (X 2) (X 1) (X 0) h (by unfold OMA.P225781.F3 at hX ⊢; linear_combination hX)
    have := hprim 2 (by rw [h0]; exact dvd_zero _) (by rw [h1]; exact dvd_zero _)
      (by rw [h2]; exact dvd_zero _)
    omega
