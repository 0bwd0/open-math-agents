import OMAStatements.S_mo_24066

namespace OMA_mo_24066_Proof

/-- For a prime `p` and `k` not divisible by `p`, no rational square equals `p * k`. -/
private lemma no_rat_sq_eq (p k : ℕ) (hp : p.Prime) (hk : ¬ p ∣ k) (q : ℚ) :
    q ^ 2 ≠ (p * k : ℚ) := by
  intro h
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have h1 : (q.num : ℚ) ^ 2 = (p * k : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq : (q.num : ℚ) = q * (q.den : ℚ) := (div_eq_iff hden).1 (Rat.num_div_den q)
    calc
      (q.num : ℚ) ^ 2 = q ^ 2 * (q.den : ℚ) ^ 2 := by rw [hq, mul_pow]
      _ = (p * k : ℚ) * (q.den : ℚ) ^ 2 := by rw [h]
  have h2 : (q.num ^ 2 : ℤ) = (p * k : ℤ) * (q.den : ℤ) ^ 2 := by
    exact_mod_cast h1
  have h3 : q.num.natAbs ^ 2 = p * k * q.den ^ 2 := by
    have habs := congrArg Int.natAbs h2
    simp only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] at habs
    exact habs
  have hp_dvd_a2 : p ∣ q.num.natAbs ^ 2 := ⟨k * q.den ^ 2, by rw [h3]; ring⟩
  have hp_dvd_a : p ∣ q.num.natAbs := hp.dvd_of_dvd_pow hp_dvd_a2
  rcases hp_dvd_a with ⟨m, hm⟩
  have h4 : p * (p * m ^ 2) = p * (k * q.den ^ 2) := by
    calc
      p * (p * m ^ 2) = (p * m) ^ 2 := by ring
      _ = q.num.natAbs ^ 2 := by rw [← hm]
      _ = p * (k * q.den ^ 2) := by rw [h3]; ring
  have h5 : p * m ^ 2 = k * q.den ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos h4
  have hp_dvd_kb2 : p ∣ k * q.den ^ 2 := ⟨m ^ 2, h5.symm⟩
  have hp_dvd_b2 : p ∣ q.den ^ 2 := (hp.dvd_mul.1 hp_dvd_kb2).resolve_left hk
  have hp_dvd_b : p ∣ q.den := hp.dvd_of_dvd_pow hp_dvd_b2
  have hp_dvd_gcd : p ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨m, hm⟩ hp_dvd_b
  rw [q.reduced] at hp_dvd_gcd
  exact hp.not_dvd_one hp_dvd_gcd

/-- Explicit realization of `ℚ(√2, √3)` with basis `1, √2, √3, √6`. -/
private structure QSqrt23 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

private lemma QSqrt23.ext {x y : QSqrt23}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp only [QSqrt23.mk.injEq]; exact ⟨ha, hb, hc, hd⟩

private def qZero : QSqrt23 := ⟨0, 0, 0, 0⟩
private def qOne : QSqrt23 := ⟨1, 0, 0, 0⟩
private def qAdd (x y : QSqrt23) : QSqrt23 :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
private def qNeg (x : QSqrt23) : QSqrt23 :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩
private def qSub (x y : QSqrt23) : QSqrt23 :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩
private def qMul (x y : QSqrt23) : QSqrt23 :=
  ⟨x.a * y.a + 2 * x.b * y.b + 3 * x.c * y.c + 6 * x.d * y.d,
   x.a * y.b + x.b * y.a + 3 * x.c * y.d + 3 * x.d * y.c,
   x.a * y.c + x.c * y.a + 2 * x.b * y.d + 2 * x.d * y.b,
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

private lemma qAdd_assoc (x y z : QSqrt23) : qAdd (qAdd x y) z = qAdd x (qAdd y z) :=
  QSqrt23.ext (by dsimp [qAdd]; ring) (by dsimp [qAdd]; ring)
    (by dsimp [qAdd]; ring) (by dsimp [qAdd]; ring)
private lemma qZero_add (x : QSqrt23) : qAdd qZero x = x :=
  QSqrt23.ext (by dsimp [qZero, qAdd]; ring) (by dsimp [qZero, qAdd]; ring)
    (by dsimp [qZero, qAdd]; ring) (by dsimp [qZero, qAdd]; ring)
private lemma qAdd_zero (x : QSqrt23) : qAdd x qZero = x :=
  QSqrt23.ext (by dsimp [qZero, qAdd]; ring) (by dsimp [qZero, qAdd]; ring)
    (by dsimp [qZero, qAdd]; ring) (by dsimp [qZero, qAdd]; ring)
private lemma qSub_eq (x y : QSqrt23) : qSub x y = qAdd x (qNeg y) :=
  QSqrt23.ext (by dsimp [qSub, qAdd, qNeg]; ring) (by dsimp [qSub, qAdd, qNeg]; ring)
    (by dsimp [qSub, qAdd, qNeg]; ring) (by dsimp [qSub, qAdd, qNeg]; ring)
private lemma qNeg_add_cancel (x : QSqrt23) : qAdd (qNeg x) x = qZero :=
  QSqrt23.ext (by dsimp [qZero, qAdd, qNeg]; ring) (by dsimp [qZero, qAdd, qNeg]; ring)
    (by dsimp [qZero, qAdd, qNeg]; ring) (by dsimp [qZero, qAdd, qNeg]; ring)
private lemma qAdd_comm (x y : QSqrt23) : qAdd x y = qAdd y x :=
  QSqrt23.ext (by dsimp [qAdd]; ring) (by dsimp [qAdd]; ring)
    (by dsimp [qAdd]; ring) (by dsimp [qAdd]; ring)
private lemma qMul_assoc (x y z : QSqrt23) : qMul (qMul x y) z = qMul x (qMul y z) :=
  QSqrt23.ext (by dsimp [qMul]; ring) (by dsimp [qMul]; ring)
    (by dsimp [qMul]; ring) (by dsimp [qMul]; ring)
private lemma qOne_mul (x : QSqrt23) : qMul qOne x = x :=
  QSqrt23.ext (by dsimp [qOne, qMul]; ring) (by dsimp [qOne, qMul]; ring)
    (by dsimp [qOne, qMul]; ring) (by dsimp [qOne, qMul]; ring)
private lemma qMul_one (x : QSqrt23) : qMul x qOne = x :=
  QSqrt23.ext (by dsimp [qOne, qMul]; ring) (by dsimp [qOne, qMul]; ring)
    (by dsimp [qOne, qMul]; ring) (by dsimp [qOne, qMul]; ring)
private lemma qLeft_distrib (x y z : QSqrt23) : qMul x (qAdd y z) = qAdd (qMul x y) (qMul x z) :=
  QSqrt23.ext (by dsimp [qAdd, qMul]; ring) (by dsimp [qAdd, qMul]; ring)
    (by dsimp [qAdd, qMul]; ring) (by dsimp [qAdd, qMul]; ring)
private lemma qRight_distrib (x y z : QSqrt23) : qMul (qAdd x y) z = qAdd (qMul x z) (qMul y z) :=
  QSqrt23.ext (by dsimp [qAdd, qMul]; ring) (by dsimp [qAdd, qMul]; ring)
    (by dsimp [qAdd, qMul]; ring) (by dsimp [qAdd, qMul]; ring)
private lemma qZero_mul (x : QSqrt23) : qMul qZero x = qZero :=
  QSqrt23.ext (by dsimp [qZero, qMul]; ring) (by dsimp [qZero, qMul]; ring)
    (by dsimp [qZero, qMul]; ring) (by dsimp [qZero, qMul]; ring)
private lemma qMul_zero (x : QSqrt23) : qMul x qZero = qZero :=
  QSqrt23.ext (by dsimp [qZero, qMul]; ring) (by dsimp [qZero, qMul]; ring)
    (by dsimp [qZero, qMul]; ring) (by dsimp [qZero, qMul]; ring)
private lemma qMul_comm (x y : QSqrt23) : qMul x y = qMul y x :=
  QSqrt23.ext (by dsimp [qMul]; ring) (by dsimp [qMul]; ring)
    (by dsimp [qMul]; ring) (by dsimp [qMul]; ring)

private instance : Zero QSqrt23 := ⟨qZero⟩
private instance : One QSqrt23 := ⟨qOne⟩
private instance : Add QSqrt23 := ⟨qAdd⟩
private instance : Neg QSqrt23 := ⟨qNeg⟩
private instance : Sub QSqrt23 := ⟨qSub⟩
private instance : Mul QSqrt23 := ⟨qMul⟩

private instance : CommRing QSqrt23 where
  add := qAdd
  add_assoc := qAdd_assoc
  zero := qZero
  zero_add := qZero_add
  add_zero := qAdd_zero
  nsmul := nsmulRec
  neg := qNeg
  sub := qSub
  sub_eq_add_neg := qSub_eq
  zsmul := zsmulRec
  neg_add_cancel := qNeg_add_cancel
  add_comm := qAdd_comm
  mul := qMul
  mul_assoc := qMul_assoc
  one := qOne
  one_mul := qOne_mul
  mul_one := qMul_one
  left_distrib := qLeft_distrib
  right_distrib := qRight_distrib
  zero_mul := qZero_mul
  mul_zero := qMul_zero
  mul_comm := qMul_comm

@[simp] private lemma q_zero_a : (0 : QSqrt23).a = 0 := rfl
@[simp] private lemma q_zero_b : (0 : QSqrt23).b = 0 := rfl
@[simp] private lemma q_zero_c : (0 : QSqrt23).c = 0 := rfl
@[simp] private lemma q_zero_d : (0 : QSqrt23).d = 0 := rfl
@[simp] private lemma q_one_a : (1 : QSqrt23).a = 1 := rfl
@[simp] private lemma q_one_b : (1 : QSqrt23).b = 0 := rfl
@[simp] private lemma q_one_c : (1 : QSqrt23).c = 0 := rfl
@[simp] private lemma q_one_d : (1 : QSqrt23).d = 0 := rfl
@[simp] private lemma q_add_a (x y : QSqrt23) : (x + y).a = x.a + y.a := rfl
@[simp] private lemma q_add_b (x y : QSqrt23) : (x + y).b = x.b + y.b := rfl
@[simp] private lemma q_add_c (x y : QSqrt23) : (x + y).c = x.c + y.c := rfl
@[simp] private lemma q_add_d (x y : QSqrt23) : (x + y).d = x.d + y.d := rfl
@[simp] private lemma q_mul_a (x y : QSqrt23) :
    (x * y).a = x.a * y.a + 2 * x.b * y.b + 3 * x.c * y.c + 6 * x.d * y.d := rfl
@[simp] private lemma q_mul_b (x y : QSqrt23) :
    (x * y).b = x.a * y.b + x.b * y.a + 3 * x.c * y.d + 3 * x.d * y.c := rfl
@[simp] private lemma q_mul_c (x y : QSqrt23) :
    (x * y).c = x.a * y.c + x.c * y.a + 2 * x.b * y.d + 2 * x.d * y.b := rfl
@[simp] private lemma q_mul_d (x y : QSqrt23) :
    (x * y).d = x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b := rfl

/-- Norm of an element of `QSqrt23` down to `ℚ`. -/
private def qNorm (x : QSqrt23) : ℚ :=
  (x.a ^ 2 - 2 * x.b ^ 2 + 3 * x.c ^ 2 - 6 * x.d ^ 2) ^ 2 - 3 * (2 * x.a * x.c - 4 * x.b * x.d) ^ 2

/-- Conjugate product `y` such that `x * y = (qNorm x, 0, 0, 0)`. -/
private def qAdj (x : QSqrt23) : QSqrt23 :=
  let s1 : QSqrt23 := ⟨x.a, -x.b, x.c, -x.d⟩
  let u : ℚ := x.a ^ 2 - 2 * x.b ^ 2 + 3 * x.c ^ 2 - 6 * x.d ^ 2
  let v : ℚ := 2 * x.a * x.c - 4 * x.b * x.d
  s1 * ⟨u, 0, -v, 0⟩

private lemma mul_qAdj (x : QSqrt23) : x * qAdj x = ⟨qNorm x, 0, 0, 0⟩ := by
  apply QSqrt23.ext <;> simp only [qAdj, qNorm, q_mul_a, q_mul_b, q_mul_c, q_mul_d] <;> ring

private lemma qNorm_ne_zero {x : QSqrt23} (hx : x ≠ 0) : qNorm x ≠ 0 := by
  intro hN
  set u : ℚ := x.a ^ 2 - 2 * x.b ^ 2 + 3 * x.c ^ 2 - 6 * x.d ^ 2
  set v : ℚ := 2 * x.a * x.c - 4 * x.b * x.d
  have huv : u ^ 2 - 3 * v ^ 2 = 0 := hN
  have hv0 : v = 0 := by
    by_contra hv
    have hsq : (u / v) ^ 2 = ((3 : ℕ) * (1 : ℕ) : ℚ) := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hv)]
      push_cast; linarith
    exact no_rat_sq_eq 3 1 Nat.prime_three (by norm_num) (u / v) hsq
  have hu0 : u = 0 := by
    rw [hv0] at huv
    nlinarith
  have hv0' : 2 * x.a * x.c - 4 * x.b * x.d = 0 := hv0
  have hu0' : x.a ^ 2 - 2 * x.b ^ 2 + 3 * x.c ^ 2 - 6 * x.d ^ 2 = 0 := hu0
  have hfac : (3 * x.c ^ 2 - 2 * x.b ^ 2) * (x.c ^ 2 - 2 * x.d ^ 2) = 0 := by
    have h1 : x.a * x.c = 2 * x.b * x.d := by linarith
    have h3 : (x.a * x.c) ^ 2 - (2 * x.b * x.d) ^ 2 = 0 := by rw [h1]; ring
    have h4 : (3 * x.c ^ 2 - 2 * x.b ^ 2) * (x.c ^ 2 - 2 * x.d ^ 2) =
        x.c ^ 2 * (x.a ^ 2 - 2 * x.b ^ 2 + 3 * x.c ^ 2 - 6 * x.d ^ 2) -
        ((x.a * x.c) ^ 2 - (2 * x.b * x.d) ^ 2) := by ring
    rw [h4, hu0', h3]; ring
  have hc0 : x.c = 0 := by
    by_contra hc
    rcases mul_eq_zero.1 hfac with hcb | hcd
    · have hsq : (2 * x.b / x.c) ^ 2 = ((2 : ℕ) * (3 : ℕ) : ℚ) := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hc)]
        push_cast; linarith
      exact no_rat_sq_eq 2 3 Nat.prime_two (by norm_num) (2 * x.b / x.c) hsq
    · have hsq : (x.c / x.d) ^ 2 = ((2 : ℕ) * (1 : ℕ) : ℚ) := by
        have hd : x.d ≠ 0 := by
          intro hd0; rw [hd0] at hcd; exact hc (by nlinarith)
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hd)]
        push_cast; linarith
      exact no_rat_sq_eq 2 1 Nat.prime_two (by norm_num) (x.c / x.d) hsq
  have hbd : x.b * x.d = 0 := by rw [hc0] at hv0'; linarith
  rcases mul_eq_zero.1 hbd with hb0 | hd0
  · have had : x.a ^ 2 - 6 * x.d ^ 2 = 0 := by rw [hc0, hb0] at hu0'; linarith
    have hd0' : x.d = 0 := by
      by_contra hd
      have hsq : (x.a / x.d) ^ 2 = ((2 : ℕ) * (3 : ℕ) : ℚ) := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hd)]
        push_cast; linarith
      exact no_rat_sq_eq 2 3 Nat.prime_two (by norm_num) (x.a / x.d) hsq
    have ha0 : x.a = 0 := by rw [hd0'] at had; nlinarith
    exact hx (QSqrt23.ext ha0 hb0 hc0 hd0')
  · have hab : x.a ^ 2 - 2 * x.b ^ 2 = 0 := by rw [hc0, hd0] at hu0'; linarith
    have hb0' : x.b = 0 := by
      by_contra hb
      have hsq : (x.a / x.b) ^ 2 = ((2 : ℕ) * (1 : ℕ) : ℚ) := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 hb)]
        push_cast; linarith
      exact no_rat_sq_eq 2 1 Nat.prime_two (by norm_num) (x.a / x.b) hsq
    have ha0 : x.a = 0 := by rw [hb0'] at hab; nlinarith
    exact hx (QSqrt23.ext ha0 hb0' hc0 hd0)

private lemma isUnit_of_ne_zero {x : QSqrt23} (hx : x ≠ 0) : IsUnit x := by
  have hN : qNorm x ≠ 0 := qNorm_ne_zero hx
  let inv : QSqrt23 := ⟨(qNorm x)⁻¹, 0, 0, 0⟩ * qAdj x
  refine ⟨⟨x, inv, ?_, ?_⟩, rfl⟩
  · calc
      x * inv = ⟨(qNorm x)⁻¹, 0, 0, 0⟩ * (x * qAdj x) := by dsimp [inv]; ring
      _ = ⟨(qNorm x)⁻¹, 0, 0, 0⟩ * ⟨qNorm x, 0, 0, 0⟩ := by rw [mul_qAdj]
      _ = 1 := by
        apply QSqrt23.ext <;> simp only [q_one_a, q_one_b, q_one_c, q_one_d,
          q_mul_a, q_mul_b, q_mul_c, q_mul_d]
        · rw [inv_mul_cancel₀ hN]; ring
        · ring
        · ring
        · ring
  · calc
      inv * x = ⟨(qNorm x)⁻¹, 0, 0, 0⟩ * (x * qAdj x) := by dsimp [inv]; ring
      _ = ⟨(qNorm x)⁻¹, 0, 0, 0⟩ * ⟨qNorm x, 0, 0, 0⟩ := by rw [mul_qAdj]
      _ = 1 := by
        apply QSqrt23.ext <;> simp only [q_one_a, q_one_b, q_one_c, q_one_d,
          q_mul_a, q_mul_b, q_mul_c, q_mul_d]
        · rw [inv_mul_cancel₀ hN]; ring
        · ring
        · ring
        · ring

private lemma isLocalRing_QSqrt23 : IsLocalRing QSqrt23 := by
  have : Nontrivial QSqrt23 := ⟨⟨1, 0, fun h => by
    have := congrArg QSqrt23.a h
    exact one_ne_zero this⟩⟩
  refine IsLocalRing.of_nonunits_add fun {x y} hx hy hxy => ?_
  have hx0 : x = 0 := by by_contra h; exact hx (isUnit_of_ne_zero h)
  have hy0 : y = 0 := by by_contra h; exact hy (isUnit_of_ne_zero h)
  rw [hx0, hy0, add_zero] at hxy
  exact not_isUnit_zero hxy

/-- Canonical ring inclusion `ℚ →+* QSqrt23`. -/
private def ratToQSqrt23 : ℚ →+* QSqrt23 where
  toFun q := ⟨q, 0, 0, 0⟩
  map_one' := rfl
  map_mul' x y := QSqrt23.ext (by simp) (by simp) (by simp) (by simp)
  map_zero' := rfl
  map_add' x y := QSqrt23.ext (by simp) (by simp) (by simp) (by simp)

@[simp] private lemma ratToQSqrt23_apply (q : ℚ) : ratToQSqrt23 q = ⟨q, 0, 0, 0⟩ := rfl

private def s2 : QSqrt23 := ⟨0, 1, 0, 0⟩
private def s3 : QSqrt23 := ⟨0, 0, 1, 0⟩
private def s6 : QSqrt23 := ⟨0, 0, 0, 1⟩

private lemma s2_sq : s2 ^ 2 = ratToQSqrt23 2 := by
  rw [sq]; apply QSqrt23.ext <;> simp [s2]

private lemma s3_sq : s3 ^ 2 = ratToQSqrt23 3 := by
  rw [sq]; apply QSqrt23.ext <;> simp [s3]

private lemma s2_mul_s3 : s2 * s3 = s6 := by
  apply QSqrt23.ext <;> simp [s2, s3, s6]

/-- In a local ring, if `f` and `g` agree on `ℚ` and `s^2 = q` for `s ≠ 0`, then `f s = ± g s`. -/
private lemma eq_or_eq_neg_of_sq_eq {U : Type} [CommRing U] [IsLocalRing U]
    (f g : QSqrt23 →+* U) (hfg : f.comp ratToQSqrt23 = g.comp ratToQSqrt23)
    (s : QSqrt23) (hs : s ≠ 0) (q : ℚ) (hsq : s ^ 2 = ratToQSqrt23 q) :
    f s = g s ∨ f s = -g s := by
  have hmul : (f s - g s) * (f s + g s) = 0 := by
    have h1 : (f s - g s) * (f s + g s) = f (s ^ 2) - g (s ^ 2) := by
      rw [map_pow, map_pow]; ring
    rw [h1, hsq]
    have h2 : f (ratToQSqrt23 q) = g (ratToQSqrt23 q) := RingHom.congr_fun hfg q
    rw [h2, sub_self]
  have h2s_ne : (2 : QSqrt23) * s ≠ 0 := by
    intro h0
    have h2u : IsUnit (2 : QSqrt23) := isUnit_of_ne_zero (by
      intro h20
      have h2eq : (2 : QSqrt23) = ratToQSqrt23 2 := by rw [map_ofNat]
      rw [h2eq, ratToQSqrt23_apply] at h20
      have := congrArg QSqrt23.a h20
      norm_num at this)
    exact hs (h2u.mul_right_eq_zero.1 h0)
  have hsum_unit : IsUnit ((f s - g s) + (f s + g s)) := by
    have heq : (f s - g s) + (f s + g s) = f ((2 : QSqrt23) * s) := by
      rw [map_mul, map_ofNat]; ring
    rw [heq]
    exact (isUnit_of_ne_zero h2s_ne).map f
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum_unit with hu | hu
  · right
    have h0 := hu.mul_right_eq_zero.1 hmul
    exact eq_neg_of_add_eq_zero_left h0
  · left
    have h0 := hu.mul_left_eq_zero.1 hmul
    exact sub_eq_zero.1 h0

end OMA_mo_24066_Proof

open OMA_mo_24066_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_24066.main) := by
  intro hmain
  have : IsLocalRing QSqrt23 := isLocalRing_QSqrt23
  have hi_local : IsLocalHom ratToQSqrt23 := by
    constructor
    intro q hq
    by_contra hq0
    have hq_eq : q = 0 := by
      by_contra hne
      exact hq0 (Ne.isUnit hne)
    rw [hq_eq, map_zero] at hq
    exact not_isUnit_zero hq
  have hi_mono : ∀ (T : CommRingCat.{0}), IsLocalRing T →
      ∀ a b : T →+* ℚ, IsLocalHom a → IsLocalHom b →
        ratToQSqrt23.comp a = ratToQSqrt23.comp b → a = b := by
    intro T _ a b _ _ hab
    ext t
    have ht := RingHom.congr_fun hab t
    exact congrArg QSqrt23.a ht
  obtain ⟨U, f, g, hU_loc, _, _, hfg, heq_univ⟩ :=
    hmain (CommRingCat.of ℚ) (CommRingCat.of QSqrt23) inferInstance inferInstance
      ratToQSqrt23 hi_local hi_mono
  have : IsLocalRing U := hU_loc
  -- Show the equalizer subring E = {x ∈ QSqrt23 | f x = g x} is a local ring (in fact a field)
  let E : Subring QSqrt23 := RingHom.eqLocus f g
  have hE_unit : ∀ x : E, x ≠ 0 → IsUnit x := by
    intro x hx
    have hx1 : x.1 ≠ 0 := fun h0 => hx (Subtype.ext h0)
    rcases isUnit_of_ne_zero hx1 with ⟨u, hu⟩
    have hu_inv_mem : (u⁻¹ : QSqrt23ˣ).1 ∈ E := by
      change f (u⁻¹ : QSqrt23ˣ).1 = g (u⁻¹ : QSqrt23ˣ).1
      have hfu : f u.1 = g u.1 := by rw [hu]; exact x.2
      calc
        f (u⁻¹ : QSqrt23ˣ).1
            = f (u⁻¹ : QSqrt23ˣ).1 * (g u.1 * g (u⁻¹ : QSqrt23ˣ).1) := by
                rw [← map_mul, Units.mul_inv, map_one, mul_one]
        _ = (f (u⁻¹ : QSqrt23ˣ).1 * f u.1) * g (u⁻¹ : QSqrt23ˣ).1 := by
                rw [← hfu, mul_assoc]
        _ = g (u⁻¹ : QSqrt23ˣ).1 := by
                rw [← map_mul, Units.inv_mul, map_one, one_mul]
    refine ⟨⟨x, ⟨(u⁻¹ : QSqrt23ˣ).1, hu_inv_mem⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext; change x.1 * (u⁻¹ : QSqrt23ˣ).1 = 1
      rw [← hu]; exact u.mul_inv
    · apply Subtype.ext; change (u⁻¹ : QSqrt23ˣ).1 * x.1 = 1
      rw [← hu]; exact u.inv_mul
  have hE_loc : IsLocalRing E := by
    have : Nontrivial E := ⟨⟨1, 0, fun h => by
      have h1 : (1 : QSqrt23) = 0 := congrArg Subtype.val h
      have h2 := congrArg QSqrt23.a h1
      exact one_ne_zero h2⟩⟩
    refine IsLocalRing.of_nonunits_add fun {x y} hx hy hxy => ?_
    have hx0 : x = 0 := by by_contra h; exact hx (hE_unit x h)
    have hy0 : y = 0 := by by_contra h; exact hy (hE_unit y h)
    rw [hx0, hy0, add_zero] at hxy
    exact not_isUnit_zero hxy
  have hsub_loc : IsLocalHom E.subtype := by
    constructor
    intro x hx
    by_contra hnu
    have hx0 : x = 0 := by by_contra h; exact hnu (hE_unit x h)
    rw [hx0, map_zero] at hx
    exact not_isUnit_zero hx
  have hfg_E : f.comp E.subtype = g.comp E.subtype := RingHom.ext fun x => x.2
  obtain ⟨k, ⟨_, hk_comp⟩, _⟩ :=
    heq_univ (CommRingCat.of E) hE_loc E.subtype hsub_loc hfg_E
  -- Every element of E must lie in the image of ℚ (so b = c = d = 0)
  have hmem_rat : ∀ x : QSqrt23, f x = g x → x.b = 0 ∧ x.c = 0 ∧ x.d = 0 := by
    intro x hx
    have hkx : ratToQSqrt23 (k ⟨x, hx⟩) = x := RingHom.congr_fun hk_comp ⟨x, hx⟩
    exact ⟨by rw [← hkx]; rfl, by rw [← hkx]; rfl, by rw [← hkx]; rfl⟩
  have hs2_ne : s2 ≠ 0 := fun h => one_ne_zero (congrArg QSqrt23.b h)
  have hs3_ne : s3 ≠ 0 := fun h => one_ne_zero (congrArg QSqrt23.c h)
  rcases eq_or_eq_neg_of_sq_eq f g hfg s2 hs2_ne 2 s2_sq with h2 | h2
  · exact one_ne_zero (hmem_rat s2 h2).1
  · rcases eq_or_eq_neg_of_sq_eq f g hfg s3 hs3_ne 3 s3_sq with h3 | h3
    · exact one_ne_zero (hmem_rat s3 h3).2.1
    · have h6 : f s6 = g s6 := by
        rw [← s2_mul_s3, map_mul, map_mul, h2, h3, neg_mul_neg]
      exact one_ne_zero (hmem_rat s6 h6).2.2
