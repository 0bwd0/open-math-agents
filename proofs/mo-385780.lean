import OMAStatements.S_mo_385780

namespace OMA.S_mo_385780.Proof

private structure K16 where
  c0 : ZMod 2
  c1 : ZMod 2
  c2 : ZMod 2
  c3 : ZMod 2
  deriving DecidableEq, Fintype

private def kZero : K16 := ⟨0, 0, 0, 0⟩
private def kOne : K16 := ⟨1, 0, 0, 0⟩
private def kAdd (x y : K16) : K16 := ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩
private def kMul (x y : K16) : K16 :=
  ⟨x.c0 * y.c0 + x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1,
   x.c0 * y.c1 + x.c1 * y.c0 + x.c1 * y.c3 + x.c2 * y.c2 + x.c2 * y.c3 + x.c3 * y.c1 + x.c3 * y.c2,
   x.c0 * y.c2 + x.c1 * y.c1 + x.c2 * y.c0 + x.c2 * y.c3 + x.c3 * y.c2 + x.c3 * y.c3,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 + x.c3 * y.c3⟩

private lemma k16_ext {x y : K16} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y := by
  cases x; cases y; subst h0 h1 h2 h3; rfl

private lemma k_add_comm (x y : K16) : kAdd x y = kAdd y x := by
  apply k16_ext <;> dsimp [kAdd] <;> ring

private lemma k_add_assoc (x y z : K16) : kAdd (kAdd x y) z = kAdd x (kAdd y z) := by
  apply k16_ext <;> dsimp [kAdd] <;> ring

private lemma k_zero_add (x : K16) : kAdd kZero x = x := by
  apply k16_ext <;> dsimp [kAdd, kZero] <;> ring

private lemma k_add_zero (x : K16) : kAdd x kZero = x := by
  apply k16_ext <;> dsimp [kAdd, kZero] <;> ring

private lemma k_neg_add_cancel (x : K16) : kAdd x x = kZero := by
  apply k16_ext <;> dsimp [kAdd, kZero] <;> exact CharTwo.add_self_eq_zero _

private lemma k_mul_comm (x y : K16) : kMul x y = kMul y x := by
  apply k16_ext <;> dsimp [kMul] <;> ring

private lemma k_mul_assoc (x y z : K16) : kMul (kMul x y) z = kMul x (kMul y z) := by
  apply k16_ext <;> dsimp [kMul] <;> ring

private lemma k_one_mul (x : K16) : kMul kOne x = x := by
  apply k16_ext <;> dsimp [kMul, kOne] <;> ring

private lemma k_mul_one (x : K16) : kMul x kOne = x := by
  apply k16_ext <;> dsimp [kMul, kOne] <;> ring

private lemma k_left_distrib (x y z : K16) : kMul x (kAdd y z) = kAdd (kMul x y) (kMul x z) := by
  apply k16_ext <;> dsimp [kMul, kAdd] <;> ring

private lemma k_right_distrib (x y z : K16) : kMul (kAdd x y) z = kAdd (kMul x z) (kMul y z) := by
  apply k16_ext <;> dsimp [kMul, kAdd] <;> ring

private lemma k_zero_mul (x : K16) : kMul kZero x = kZero := by
  apply k16_ext <;> dsimp [kMul, kZero] <;> ring

private lemma k_mul_zero (x : K16) : kMul x kZero = kZero := by
  apply k16_ext <;> dsimp [kMul, kZero] <;> ring

private def kNsmul : ℕ → K16 → K16
  | 0, _ => kZero
  | n + 1, x => kAdd (kNsmul n x) x

private def kZsmul : ℤ → K16 → K16
  | Int.ofNat n, x => kNsmul n x
  | Int.negSucc n, x => kNsmul (n + 1) x

private instance : CommRing K16 :=
  { add := kAdd
    add_assoc := k_add_assoc
    zero := kZero
    zero_add := k_zero_add
    add_zero := k_add_zero
    nsmul := kNsmul
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := id
    sub := kAdd
    sub_eq_add_neg := fun _ _ => rfl
    zsmul := kZsmul
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := k_neg_add_cancel
    add_comm := k_add_comm
    mul := kMul
    left_distrib := k_left_distrib
    right_distrib := k_right_distrib
    zero_mul := k_zero_mul
    mul_zero := k_mul_zero
    mul_assoc := k_mul_assoc
    one := kOne
    one_mul := k_one_mul
    mul_one := k_mul_one
    mul_comm := k_mul_comm }

private lemma k_mul_def (x y : K16) : x * y = kMul x y := rfl
private lemma k_add_def (x y : K16) : x + y = kAdd x y := rfl
private lemma k_zero_def : (0 : K16) = kZero := rfl
private lemma k_one_def : (1 : K16) = kOne := rfl

private def t16 : K16 := ⟨0, 1, 0, 0⟩
private def u16 : K16 := ⟨0, 0, 0, 1⟩
private def u16Inv : K16 := ⟨1, 1, 1, 1⟩
private def t16Inv : K16 := ⟨1, 0, 0, 1⟩

private lemma k16_add_self (x : K16) : x + x = 0 := by
  revert x; decide

private lemma k16_mul_eq_zero : ∀ x y : K16, x * y = 0 → x = 0 ∨ y = 0 := by decide

private lemma k16_pow_three_eq_zero (x : K16) (hx : x ^ 3 = 0) : x = 0 := by
  revert x hx; decide

private lemma k16_sq_add (x y : K16) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  revert x y; decide

private lemma k16_frob4 (x : K16) : (((x ^ 2) ^ 2) ^ 2) ^ 2 = x := by
  revert x; decide

private lemma k16_t_poly : t16 ^ 4 + t16 + 1 = 0 := by decide
private lemma k16_t_pow5_ne : t16 ^ 5 ≠ 1 := by decide
private lemma k16_t_frob_ne : t16 ^ 2 ≠ t16 := by decide
private lemma k16_t_frob2_ne : t16 ^ 4 ≠ t16 := by decide
private lemma k16_t_frob3_ne : t16 ^ 8 ≠ t16 := by decide
private lemma k16_t4_sq : (t16 ^ 4) ^ 2 = t16 ^ 8 := by decide
private lemma k16_t8_sq : (t16 ^ 8) ^ 2 = t16 := by decide
private lemma k16_u_cond : u16 * (u16 ^ 2) = t16 * (((t16 ^ 2) ^ 2) ^ 2) := by decide
private lemma k16_roots :
    ∀ r : K16, r ^ 4 + r + 1 = 0 → r = t16 ∨ r = t16 ^ 2 ∨ r = t16 ^ 4 ∨ r = t16 ^ 8 := by
  decide
private lemma k16_pow5_norm : ∀ v : K16, v ≠ 0 → (v * v ^ 8) ^ 5 = 1 := by decide
private lemma k16_pow15_eq_one : ∀ v : K16, v ≠ 0 → v ^ 15 = 1 := by decide
private lemma k16_basis : ∀ x : K16,
    x = (if x.c0 = 1 then 1 else 0) + (if x.c1 = 1 then 1 else 0) * t16 +
      (if x.c2 = 1 then 1 else 0) * t16 ^ 2 + (if x.c3 = 1 then 1 else 0) * t16 ^ 3 := by
  decide

private def alpha : K16 →+* K16 where
  toFun x := x ^ 2
  map_one' := by decide
  map_mul' x y := by ring
  map_zero' := by decide
  map_add' x y := k16_sq_add x y

private def alpha2 : K16 →+* K16 := alpha.comp alpha
private def alpha3 : K16 →+* K16 := alpha.comp alpha2

private lemma alpha_apply (x : K16) : alpha x = x ^ 2 := rfl
private lemma alpha2_apply (x : K16) : alpha2 x = (x ^ 2) ^ 2 := rfl
private lemma alpha3_apply (x : K16) : alpha3 x = ((x ^ 2) ^ 2) ^ 2 := rfl

private lemma alpha_alpha3 (x : K16) : alpha (alpha3 x) = x := k16_frob4 x
private lemma alpha3_alpha (x : K16) : alpha3 (alpha x) = x := k16_frob4 x
private lemma alpha2_alpha2 (x : K16) : alpha2 (alpha2 x) = x := k16_frob4 x
private lemma alpha_alpha (x : K16) : alpha (alpha x) = alpha2 x := rfl
private lemma alpha_alpha2 (x : K16) : alpha (alpha2 x) = alpha3 x := rfl
private lemma alpha2_alpha (x : K16) : alpha2 (alpha x) = alpha3 x := rfl
private lemma alpha2_alpha3 (x : K16) : alpha2 (alpha3 x) = alpha x := by
  have := k16_frob4 (alpha x)
  simpa [alpha_apply, alpha2_apply, alpha3_apply] using this
private lemma alpha3_alpha2 (x : K16) : alpha3 (alpha2 x) = alpha x := by
  have := k16_frob4 (alpha x)
  simpa [alpha_apply, alpha2_apply, alpha3_apply] using this
private lemma alpha3_alpha3 (x : K16) : alpha3 (alpha3 x) = alpha2 x := by
  have := k16_frob4 (alpha2 x)
  simpa [alpha_apply, alpha2_apply, alpha3_apply] using this

private structure R4 where
  a : K16
  b1 : K16
  b2 : K16
  b3 : K16
  deriving DecidableEq

private def rZero : R4 := ⟨0, 0, 0, 0⟩
private def rOne : R4 := ⟨1, 0, 0, 0⟩
private def rAdd (p q : R4) : R4 := ⟨p.a + q.a, p.b1 + q.b1, p.b2 + q.b2, p.b3 + q.b3⟩
private def rMul (p q : R4) : R4 :=
  ⟨p.a * q.a,
   p.a * q.b1 + p.b1 * alpha q.a,
   p.a * q.b2 + p.b2 * alpha3 q.a,
   p.a * q.b3 + p.b3 * alpha2 q.a + p.b1 * alpha q.b1 + t16 * p.b2 * alpha3 q.b2⟩

private lemma r4_ext {x y : R4} (ha : x.a = y.a) (h1 : x.b1 = y.b1)
    (h2 : x.b2 = y.b2) (h3 : x.b3 = y.b3) : x = y := by
  cases x; cases y; subst ha h1 h2 h3; rfl

private lemma r_add_comm (x y : R4) : rAdd x y = rAdd y x := by
  apply r4_ext <;> dsimp [rAdd] <;> ring

private lemma r_add_assoc (x y z : R4) : rAdd (rAdd x y) z = rAdd x (rAdd y z) := by
  apply r4_ext <;> dsimp [rAdd] <;> ring

private lemma r_zero_add (x : R4) : rAdd rZero x = x := by
  apply r4_ext <;> dsimp [rAdd, rZero] <;> ring

private lemma r_add_zero (x : R4) : rAdd x rZero = x := by
  apply r4_ext <;> dsimp [rAdd, rZero] <;> ring

private lemma r_neg_add_cancel (x : R4) : rAdd x x = rZero := by
  apply r4_ext <;> dsimp [rAdd, rZero] <;> exact k16_add_self _

private lemma r_mul_assoc (x y z : R4) : rMul (rMul x y) z = rMul x (rMul y z) := by
  apply r4_ext <;> dsimp [rMul] <;>
    (try simp only [map_add, map_mul, alpha_alpha, alpha_alpha2, alpha_alpha3,
      alpha2_alpha, alpha2_alpha2, alpha2_alpha3, alpha3_alpha, alpha3_alpha2, alpha3_alpha3]) <;>
    ring

private lemma r_one_mul (x : R4) : rMul rOne x = x := by
  apply r4_ext <;> dsimp [rMul, rOne] <;>
    (try simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul])

private lemma r_mul_one (x : R4) : rMul x rOne = x := by
  apply r4_ext <;> dsimp [rMul, rOne] <;>
    (try simp only [map_one, map_zero, mul_one, mul_zero, add_zero, zero_add])

private lemma r_left_distrib (x y z : R4) : rMul x (rAdd y z) = rAdd (rMul x y) (rMul x z) := by
  apply r4_ext <;> dsimp [rMul, rAdd] <;> (try simp only [map_add]) <;> ring

private lemma r_right_distrib (x y z : R4) : rMul (rAdd x y) z = rAdd (rMul x z) (rMul y z) := by
  apply r4_ext <;> dsimp [rMul, rAdd] <;> ring

private lemma r_zero_mul (x : R4) : rMul rZero x = rZero := by
  apply r4_ext <;> dsimp [rMul, rZero] <;> ring

private lemma r_mul_zero (x : R4) : rMul x rZero = rZero := by
  apply r4_ext <;> dsimp [rMul, rZero] <;> (try simp only [map_zero]) <;> ring

private def rNsmul : ℕ → R4 → R4
  | 0, _ => rZero
  | n + 1, x => rAdd (rNsmul n x) x

private def rZsmul : ℤ → R4 → R4
  | Int.ofNat n, x => rNsmul n x
  | Int.negSucc n, x => rNsmul (n + 1) x

private instance r4Ring : Ring R4 :=
  { add := rAdd
    add_assoc := r_add_assoc
    zero := rZero
    zero_add := r_zero_add
    add_zero := r_add_zero
    nsmul := rNsmul
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    neg := id
    sub := rAdd
    sub_eq_add_neg := fun _ _ => rfl
    zsmul := rZsmul
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := r_neg_add_cancel
    add_comm := r_add_comm
    mul := rMul
    left_distrib := r_left_distrib
    right_distrib := r_right_distrib
    zero_mul := r_zero_mul
    mul_zero := r_mul_zero
    mul_assoc := r_mul_assoc
    one := rOne
    one_mul := r_one_mul
    mul_one := r_mul_one }

private lemma r_mul_def (x y : R4) : x * y = rMul x y := rfl
private lemma r_add_def (x y : R4) : x + y = rAdd x y := rfl
private lemma r_zero_def : (0 : R4) = rZero := rfl
private lemma r_one_def : (1 : R4) = rOne := rfl

private def phiFun (p : R4) : R4 :=
  ⟨alpha p.a, u16 * alpha2 p.b2, p.b1, t16 * alpha3 p.b3⟩

private def phiInvFun (p : R4) : R4 :=
  ⟨alpha3 p.a, p.b2, alpha2 (u16Inv * p.b1), alpha (t16Inv * p.b3)⟩

private lemma k16_u_inv : u16 * u16Inv = 1 := by decide
private lemma k16_t_inv : t16 * t16Inv = 1 := by decide

private def phi_equiv : R4 ≃+* R4ᵐᵒᵖ where
  toFun p := MulOpposite.op (phiFun p)
  invFun q := phiInvFun (MulOpposite.unop q)
  left_inv p := by
    rcases p with ⟨pa, pb1, pb2, pb3⟩
    apply r4_ext
    · exact alpha3_alpha pa
    · exact Eq.refl pb1
    · change alpha2 (u16Inv * (u16 * alpha2 pb2)) = pb2
      rw [← mul_assoc, mul_comm u16Inv u16, k16_u_inv, one_mul, alpha2_alpha2]
    · change alpha (t16Inv * (t16 * alpha3 pb3)) = pb3
      rw [← mul_assoc, mul_comm t16Inv t16, k16_t_inv, one_mul, alpha_alpha3]
  right_inv q := by
    rcases q with ⟨⟨pa, pb1, pb2, pb3⟩⟩
    apply MulOpposite.unop_injective
    change phiFun (phiInvFun ⟨pa, pb1, pb2, pb3⟩) = ⟨pa, pb1, pb2, pb3⟩
    apply r4_ext
    · exact alpha_alpha3 pa
    · change u16 * alpha2 (alpha2 (u16Inv * pb1)) = pb1
      rw [alpha2_alpha2, ← mul_assoc, k16_u_inv, one_mul]
    · exact Eq.refl pb2
    · change t16 * alpha3 (alpha (t16Inv * pb3)) = pb3
      rw [alpha3_alpha, ← mul_assoc, k16_t_inv, one_mul]
  map_mul' p q := by
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_mul]
    change phiFun (p * q) = phiFun q * phiFun p
    simp only [r_mul_def, rMul, phiFun]
    apply r4_ext <;> dsimp <;>
      (try simp only [map_add, map_mul, alpha_alpha, alpha_alpha2, alpha_alpha3,
        alpha2_alpha, alpha2_alpha2, alpha2_alpha3, alpha3_alpha, alpha3_alpha2, alpha3_alpha3])
    · ring
    · ring
    · ring
    · have h2 : u16 * alpha2 q.b2 * (alpha u16 * alpha3 p.b2) =
          (u16 * alpha u16) * alpha3 p.b2 * alpha2 q.b2 := by ring
      have h3 : (u16 * alpha u16) = t16 * alpha3 t16 := by
        simpa [alpha_apply, alpha3_apply] using k16_u_cond
      rw [h2, h3]
      ring
  map_add' p q := by
    rcases p with ⟨pa, pb1, pb2, pb3⟩
    rcases q with ⟨qa, qb1, qb2, qb3⟩
    apply MulOpposite.unop_injective
    rw [MulOpposite.unop_add]
    change phiFun (rAdd ⟨pa, pb1, pb2, pb3⟩ ⟨qa, qb1, qb2, qb3⟩) =
      rAdd (phiFun ⟨pa, pb1, pb2, pb3⟩) (phiFun ⟨qa, qb1, qb2, qb3⟩)
    apply r4_ext
    · exact map_add alpha pa qa
    · change u16 * alpha2 (kAdd pb2 qb2) = kAdd (u16 * alpha2 pb2) (u16 * alpha2 qb2)
      change u16 * alpha2 (pb2 + qb2) = u16 * alpha2 pb2 + u16 * alpha2 qb2
      rw [map_add]; ring
    · exact Eq.refl (kAdd pb1 qb1)
    · change t16 * alpha3 (pb3 + qb3) = t16 * alpha3 pb3 + t16 * alpha3 qb3
      rw [map_add]; ring

private lemma r4_nil_iff (p : R4) : p ^ 3 = 0 ↔ p.a = 0 := by
  have hpow3 : ∀ q : R4, q ^ 3 = (q * q) * q := fun q => by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
  have hp3 : (p ^ 3).a = p.a ^ 3 := by
    rw [hpow3]
    simp only [r_mul_def, rMul]
    ring
  constructor
  · intro h
    have ha : p.a ^ 3 = 0 := by rw [← hp3, h]; rfl
    exact k16_pow_three_eq_zero p.a ha
  · intro ha
    have hp2 : p * p = ⟨0, 0, 0, p.b1 * alpha p.b1 + t16 * p.b2 * alpha3 p.b2⟩ := by
      simp only [r_mul_def, rMul]
      apply r4_ext <;> dsimp <;> rw [ha] <;>
        (try simp only [zero_mul, mul_zero, map_zero, add_zero, zero_add])
    rw [hpow3, hp2, r_mul_def, r_zero_def]
    apply r4_ext <;> dsimp [rMul, rZero] <;> rw [ha] <;>
      (try simp only [zero_mul, mul_zero, map_zero, add_zero])

private def iota (a : K16) : R4 := ⟨a, 0, 0, 0⟩
private def X4 : R4 := ⟨0, 1, 0, 0⟩
private def Y4 : R4 := ⟨0, 0, 1, 0⟩
private def Z4 : R4 := ⟨0, 0, 0, 1⟩

private lemma r4_no_involution :
    ¬ ∃ f : R4 ≃+* R4ᵐᵒᵖ, Function.Involutive (fun x : R4 => MulOpposite.unop (f x)) := by
  rintro ⟨f, hinv⟩
  let ψ : R4 → R4 := fun x => MulOpposite.unop (f x)
  have hψ_add : ∀ x y : R4, ψ (x + y) = ψ x + ψ y := fun x y => by
    dsimp [ψ]; rw [map_add]; rfl
  have hψ_mul : ∀ x y : R4, ψ (x * y) = ψ y * ψ x := fun x y => by
    dsimp [ψ]; rw [map_mul]; rfl
  have hψ_one : ψ 1 = 1 := by dsimp [ψ]; rw [map_one]; rfl
  have hψ_zero : ψ 0 = 0 := by dsimp [ψ]; rw [map_zero]; rfl
  have hψ_nil : ∀ p : R4, (ψ p).a = 0 ↔ p.a = 0 := by
    intro p
    rw [← r4_nil_iff, ← r4_nil_iff]
    have hp3 : ψ (p ^ 3) = (ψ p) ^ 3 := by
      rw [pow_three, pow_three, hψ_mul, hψ_mul, mul_assoc]
    constructor
    · intro h
      have h0 : ψ (p ^ 3) = 0 := by rw [hp3, h]
      have h00 := congrArg ψ h0
      have hinv3 : ψ (ψ (p ^ 3)) = p ^ 3 := hinv (p ^ 3)
      rw [hinv3, hψ_zero] at h00
      exact h00
    · intro h
      rw [← hp3, h, hψ_zero]
  let τFun : K16 → K16 := fun a => (ψ (iota a)).a
  have hψ_proj : ∀ p : R4, (ψ p).a = τFun p.a := by
    intro p
    let diff : R4 := p + iota p.a
    have hdiff : diff.a = 0 := k16_add_self p.a
    have h0 : (ψ diff).a = 0 := (hψ_nil diff).mpr hdiff
    have hsum : ψ diff = ψ p + ψ (iota p.a) := hψ_add p (iota p.a)
    have ha0 : (ψ p).a + (ψ (iota p.a)).a = 0 := by
      have := congrArg R4.a hsum
      rw [h0] at this
      exact this.symm
    have hadd := congrArg (fun z => z + (ψ (iota p.a)).a) ha0
    simpa [add_assoc, k16_add_self] using hadd
  let τ : K16 →+* K16 :=
    { toFun := τFun
      map_one' := by
        change (ψ (iota 1)).a = 1
        have : iota 1 = 1 := rfl
        rw [this, hψ_one]; rfl
      map_mul' := fun a b => by
        dsimp [τFun]
        have hi : iota (a * b) = iota a * iota b := by
          simp only [r_mul_def, rMul, iota]
          apply r4_ext <;> dsimp <;> (try simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add])
        rw [hi, hψ_mul]
        change (ψ (iota b) * ψ (iota a)).a = _
        change (ψ (iota b)).a * (ψ (iota a)).a = _
        ring
      map_zero' := by
        dsimp [τFun]
        have : iota 0 = 0 := rfl
        rw [this, hψ_zero]; rfl
      map_add' := fun a b => by
        dsimp [τFun]
        have hi : iota (a + b) = iota a + iota b := rfl
        rw [hi, hψ_add]; rfl }
  have hτ_inv : ∀ a : K16, τ (τ a) = a := by
    intro a
    have h1 : τFun (ψ (iota a)).a = (ψ (ψ (iota a))).a := (hψ_proj (ψ (iota a))).symm
    have h2 : ψ (ψ (iota a)) = iota a := hinv (iota a)
    change τFun (ψ (iota a)).a = a
    rw [h1, h2]
    rfl
  have hτ_poly : (τ t16) ^ 4 + (τ t16) + 1 = 0 := by
    rw [← map_pow, ← map_add, ← map_one τ, ← map_add, k16_t_poly, map_zero]
  have hτ_cases : τ t16 = t16 ∨ τ t16 = t16 ^ 4 := by
    rcases k16_roots (τ t16) hτ_poly with h1 | h2 | h4 | h8
    · exact Or.inl h1
    · exfalso
      have hsq : τ (t16 ^ 2) = t16 ^ 4 := by rw [map_pow, h2]; ring
      have h2' := hτ_inv t16
      rw [h2, hsq] at h2'
      exact k16_t_frob2_ne h2'
    · exact Or.inr h4
    · exfalso
      have h8' : τ (t16 ^ 8) = t16 ^ 4 := by
        rw [map_pow, h8]
        decide
      have h2' := hτ_inv t16
      rw [h8, h8'] at h2'
      exact k16_t_frob2_ne h2'
  have hα2_τ_ne : alpha2 (τ t16) ≠ τ t16 := by
    rcases hτ_cases with h | h <;> rw [h, alpha2_apply]
    · exact k16_t_frob2_ne
    · rw [k16_t4_sq, k16_t8_sq]; exact k16_t_frob2_ne.symm
  have hXa : (ψ X4).a = 0 := (hψ_nil X4).mpr rfl
  have hYa : (ψ Y4).a = 0 := (hψ_nil Y4).mpr rfl
  have hXu : (ψ X4).b1 = 0 := by
    have hmul : X4 * iota t16 = iota (alpha t16) * X4 := by
      simp only [r_mul_def, rMul, X4, iota]
      apply r4_ext <;> dsimp <;> (try simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one])
    have hψm := congrArg (fun p : R4 => p.b1) (congrArg ψ hmul)
    rw [hψ_mul, hψ_mul] at hψm
    have hlhs : (ψ (iota t16) * ψ X4).b1 = τ t16 * (ψ X4).b1 := by
      change (ψ (iota t16)).a * (ψ X4).b1 + (ψ (iota t16)).b1 * alpha (ψ X4).a = τ t16 * (ψ X4).b1
      rw [hψ_proj, hXa, map_zero, mul_zero, add_zero]
      rfl
    have hrhs : (ψ X4 * ψ (iota (alpha t16))).b1 = (ψ X4).b1 * alpha (τ (alpha t16)) := by
      change (ψ X4).a * (ψ (iota (alpha t16))).b1 + (ψ X4).b1 * alpha (ψ (iota (alpha t16))).a =
        (ψ X4).b1 * alpha (τ (alpha t16))
      rw [hXa, zero_mul, zero_add, hψ_proj]
      rfl
    rw [hlhs, hrhs] at hψm
    have hτ_alpha : τ (alpha t16) = alpha (τ t16) := by
      rw [alpha_apply, map_pow, alpha_apply]
    rw [hτ_alpha, alpha_alpha] at hψm
    have hdiff : (ψ X4).b1 * (τ t16 + alpha2 (τ t16)) = 0 := by
      have := congrArg (fun z => z + (ψ X4).b1 * alpha2 (τ t16)) hψm
      calc (ψ X4).b1 * (τ t16 + alpha2 (τ t16))
          = τ t16 * (ψ X4).b1 + (ψ X4).b1 * alpha2 (τ t16) := by ring
        _ = (ψ X4).b1 * alpha2 (τ t16) + (ψ X4).b1 * alpha2 (τ t16) := this
        _ = 0 := k16_add_self _
    rcases k16_mul_eq_zero _ _ hdiff with hb1 | hne
    · exact hb1
    · exfalso
      have := congrArg (fun z => z + τ t16) hne
      have hsum : τ t16 + alpha2 (τ t16) + τ t16 = alpha2 (τ t16) := by
        calc τ t16 + alpha2 (τ t16) + τ t16 = (τ t16 + τ t16) + alpha2 (τ t16) := by ring
          _ = 0 + alpha2 (τ t16) := by rw [k16_add_self]
          _ = alpha2 (τ t16) := zero_add _
      rw [hsum, zero_add] at this
      exact hα2_τ_ne this
  have hYv : (ψ Y4).b2 = 0 := by
    have hmul : Y4 * iota t16 = iota (alpha3 t16) * Y4 := by
      simp only [r_mul_def, rMul, Y4, iota]
      apply r4_ext <;> dsimp <;> (try simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one])
    have hψm := congrArg (fun p : R4 => p.b2) (congrArg ψ hmul)
    rw [hψ_mul, hψ_mul] at hψm
    have hlhs : (ψ (iota t16) * ψ Y4).b2 = τ t16 * (ψ Y4).b2 := by
      change (ψ (iota t16)).a * (ψ Y4).b2 + (ψ (iota t16)).b2 * alpha3 (ψ Y4).a = τ t16 * (ψ Y4).b2
      rw [hψ_proj, hYa, map_zero, mul_zero, add_zero]
      rfl
    have hrhs : (ψ Y4 * ψ (iota (alpha3 t16))).b2 = (ψ Y4).b2 * alpha3 (τ (alpha3 t16)) := by
      change (ψ Y4).a * (ψ (iota (alpha3 t16))).b2 + (ψ Y4).b2 * alpha3 (ψ (iota (alpha3 t16))).a =
        (ψ Y4).b2 * alpha3 (τ (alpha3 t16))
      rw [hYa, zero_mul, zero_add, hψ_proj]
      rfl
    rw [hlhs, hrhs] at hψm
    have hτ_alpha3 : τ (alpha3 t16) = alpha3 (τ t16) := by
      simp only [alpha3_apply, map_pow]
    rw [hτ_alpha3, alpha3_alpha3] at hψm
    have hdiff : (ψ Y4).b2 * (τ t16 + alpha2 (τ t16)) = 0 := by
      have := congrArg (fun z => z + (ψ Y4).b2 * alpha2 (τ t16)) hψm
      calc (ψ Y4).b2 * (τ t16 + alpha2 (τ t16))
          = τ t16 * (ψ Y4).b2 + (ψ Y4).b2 * alpha2 (τ t16) := by ring
        _ = (ψ Y4).b2 * alpha2 (τ t16) + (ψ Y4).b2 * alpha2 (τ t16) := this
        _ = 0 := k16_add_self _
    rcases k16_mul_eq_zero _ _ hdiff with hb2 | hne
    · exact hb2
    · exfalso
      have := congrArg (fun z => z + τ t16) hne
      have hsum : τ t16 + alpha2 (τ t16) + τ t16 = alpha2 (τ t16) := by
        calc τ t16 + alpha2 (τ t16) + τ t16 = (τ t16 + τ t16) + alpha2 (τ t16) := by ring
          _ = 0 + alpha2 (τ t16) := by rw [k16_add_self]
          _ = alpha2 (τ t16) := zero_add _
      rw [hsum, zero_add] at this
      exact hα2_τ_ne this
  let v : K16 := (ψ X4).b2
  let u' : K16 := (ψ Y4).b1
  have hX_split : ψ X4 = iota v * Y4 + iota ((ψ X4).b3) * Z4 := by
    simp only [r_add_def, r_mul_def, rAdd, rMul, iota, Y4, Z4]
    apply r4_ext <;> dsimp [v]
    · exact hXa
    · rw [hXu]; simp only [map_zero, mul_zero, zero_mul, add_zero]
    · simp only [map_zero, mul_zero, zero_mul, add_zero, mul_one]
    · simp only [map_zero, mul_zero, zero_mul, add_zero, mul_one, zero_add]
  have hZ_eq : Z4 = X4 * X4 := by
    simp only [r_mul_def, rMul, X4, Z4]
    apply r4_ext <;> dsimp <;> (try simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one, map_one])
  have hψZ_b1 : (ψ Z4).b1 = 0 := by
    rw [hZ_eq, hψ_mul]
    change (ψ X4).a * (ψ X4).b1 + (ψ X4).b1 * alpha (ψ X4).a = 0
    rw [hXa, hXu, zero_mul, zero_mul, add_zero]
  have hψ_double_X : (ψ (ψ X4)).b1 = u' * alpha (τ v) := by
    rw [hX_split, hψ_add, hψ_mul, hψ_mul]
    have h1 : (ψ Y4 * ψ (iota v)).b1 = u' * alpha (τ v) := by
      change (ψ Y4).a * (ψ (iota v)).b1 + (ψ Y4).b1 * alpha (ψ (iota v)).a = u' * alpha (τ v)
      rw [hYa, zero_mul, zero_add, hψ_proj]
      rfl
    have h2 : (ψ Z4 * ψ (iota (ψ X4).b3)).b1 = 0 := by
      change (ψ Z4).a * (ψ (iota (ψ X4).b3)).b1 + (ψ Z4).b1 * alpha (ψ (iota (ψ X4).b3)).a = 0
      have hZa : (ψ Z4).a = 0 := (hψ_nil Z4).mpr rfl
      rw [hZa, hψZ_b1, zero_mul, zero_mul, add_zero]
    change (ψ Y4 * ψ (iota v)).b1 + (ψ Z4 * ψ (iota (ψ X4).b3)).b1 = u' * alpha (τ v)
    rw [h1, h2, add_zero]
  have hinv_b1 : u' * alpha (τ v) = 1 := by
    rw [← hψ_double_X]
    have h1 : ψ (ψ X4) = X4 := hinv X4
    rw [h1]
    rfl
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv, map_zero, map_zero, mul_zero] at hinv_b1
    exact (by decide : (0 : K16) ≠ 1) hinv_b1
  have hY2_eq : Y4 * Y4 = iota t16 * Z4 := by
    simp only [r_mul_def, rMul, Y4, Z4, iota]
    apply r4_ext <;> dsimp <;> simp [map_zero, map_one]
  have hψX2 : (ψ Z4).b3 = t16 * v * alpha3 v := by
    rw [hZ_eq, hψ_mul]
    change (ψ X4).a * (ψ X4).b3 + (ψ X4).b3 * alpha2 (ψ X4).a +
        (ψ X4).b1 * alpha (ψ X4).b1 + t16 * (ψ X4).b2 * alpha3 (ψ X4).b2 =
      t16 * v * alpha3 v
    rw [hXa, hXu]
    change 0 * (ψ X4).b3 + (ψ X4).b3 * alpha2 0 + 0 * alpha 0 + t16 * v * alpha3 v =
      t16 * v * alpha3 v
    simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add]
  have hψY2_a : (ψ (Y4 * Y4)).b3 = u' * alpha u' := by
    rw [hψ_mul]
    change (ψ Y4).a * (ψ Y4).b3 + (ψ Y4).b3 * alpha2 (ψ Y4).a +
        (ψ Y4).b1 * alpha (ψ Y4).b1 + t16 * (ψ Y4).b2 * alpha3 (ψ Y4).b2 =
      u' * alpha u'
    rw [hYa, hYv]
    change 0 * (ψ Y4).b3 + (ψ Y4).b3 * alpha2 0 + u' * alpha u' + t16 * 0 * alpha3 0 =
      u' * alpha u'
    simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add]
  have hψY2_b : (ψ (Y4 * Y4)).b3 = t16 * v * alpha3 v * alpha2 (τ t16) := by
    rw [hY2_eq, hψ_mul]
    have hZa : (ψ Z4).a = 0 := (hψ_nil Z4).mpr rfl
    have hZb2 : (ψ Z4).b2 = 0 := by
      rw [hZ_eq, hψ_mul]
      change (ψ X4).a * (ψ X4).b2 + (ψ X4).b2 * alpha3 (ψ X4).a = 0
      rw [hXa, map_zero, zero_mul, mul_zero, add_zero]
    change (ψ Z4).a * (ψ (iota t16)).b3 + (ψ Z4).b3 * alpha2 (ψ (iota t16)).a +
        (ψ Z4).b1 * alpha (ψ (iota t16)).b1 + t16 * (ψ Z4).b2 * alpha3 (ψ (iota t16)).b2 =
      t16 * v * alpha3 v * alpha2 (τ t16)
    rw [hZa, hψZ_b1, hZb2, hψX2, hψ_proj]
    change 0 * (ψ (iota t16)).b3 + t16 * v * alpha3 v * alpha2 (τ t16) +
        0 * alpha (ψ (iota t16)).b1 + t16 * 0 * alpha3 (ψ (iota t16)).b2 =
      t16 * v * alpha3 v * alpha2 (τ t16)
    ring
  have h_compat : u' * alpha u' = t16 * v * alpha3 v * alpha2 (τ t16) := by
    rw [← hψY2_a, hψY2_b]
  have h_prod : (t16 * alpha2 (τ t16)) * (v * alpha3 v * alpha (τ v) * alpha2 (τ v)) = 1 := by
    have h_uu : (u' * alpha u') * (alpha (τ v) * alpha2 (τ v)) = 1 := by
      have h1 : alpha (u' * alpha (τ v)) = alpha 1 := congrArg alpha hinv_b1
      rw [map_mul, alpha_alpha, map_one] at h1
      calc (u' * alpha u') * (alpha (τ v) * alpha2 (τ v))
          = (u' * alpha (τ v)) * (alpha u' * alpha2 (τ v)) := by ring
        _ = 1 * 1 := by rw [hinv_b1, h1]
        _ = 1 := one_mul 1
    rw [h_compat] at h_uu
    calc (t16 * alpha2 (τ t16)) * (v * alpha3 v * alpha (τ v) * alpha2 (τ v))
        = (t16 * v * alpha3 v * alpha2 (τ t16)) * (alpha (τ v) * alpha2 (τ v)) := by ring
      _ = 1 := h_uu
  rcases hτ_cases with hτ_id | hτ_sq
  · have hτ_eq : ∀ x : K16, τ x = x := by
      intro x
      have hτ01 : ∀ c : ZMod 2, τ (if c = 1 then 1 else 0) = if c = 1 then 1 else 0 := fun c => by
        split_ifs <;> simp
      calc τ x = τ ((if x.c0 = 1 then 1 else 0) + (if x.c1 = 1 then 1 else 0) * t16 +
              (if x.c2 = 1 then 1 else 0) * t16 ^ 2 + (if x.c3 = 1 then 1 else 0) * t16 ^ 3) :=
            congrArg τ (k16_basis x)
        _ = (if x.c0 = 1 then 1 else 0) + (if x.c1 = 1 then 1 else 0) * t16 +
              (if x.c2 = 1 then 1 else 0) * t16 ^ 2 + (if x.c3 = 1 then 1 else 0) * t16 ^ 3 := by
            simp only [map_add, map_mul, map_pow, hτ01, hτ_id]
        _ = x := (k16_basis x).symm
    rw [hτ_eq t16, hτ_eq v] at h_prod
    have hnorm1 : v * alpha3 v * alpha v * alpha2 v = 1 := by
      have h15 : (v * alpha3 v * alpha v * alpha2 v) = v ^ 15 := by
        simp only [alpha_apply, alpha2_apply, alpha3_apply]
        ring
      rw [h15]
      exact k16_pow15_eq_one v hv0
    rw [hnorm1, mul_one] at h_prod
    have : t16 * (t16 ^ 2) ^ 2 ≠ 1 := by decide
    exact this h_prod
  · have hτ_eq : ∀ x : K16, τ x = alpha2 x := by
      intro x
      have hτ01 : ∀ c : ZMod 2, τ (if c = 1 then 1 else 0) = alpha2 (if c = 1 then 1 else 0) :=
        fun c => by split_ifs <;> simp
      have ha2_t : alpha2 t16 = t16 ^ 4 := rfl
      calc τ x = τ ((if x.c0 = 1 then 1 else 0) + (if x.c1 = 1 then 1 else 0) * t16 +
              (if x.c2 = 1 then 1 else 0) * t16 ^ 2 + (if x.c3 = 1 then 1 else 0) * t16 ^ 3) :=
            congrArg τ (k16_basis x)
        _ = alpha2 ((if x.c0 = 1 then 1 else 0) + (if x.c1 = 1 then 1 else 0) * t16 +
              (if x.c2 = 1 then 1 else 0) * t16 ^ 2 + (if x.c3 = 1 then 1 else 0) * t16 ^ 3) := by
            simp only [map_add, map_mul, map_pow, hτ01, hτ_sq, ha2_t]
        _ = alpha2 x := congrArg alpha2 (k16_basis x).symm
    rw [hτ_eq t16, hτ_eq v] at h_prod
    rw [alpha2_alpha2, alpha_alpha2, alpha2_alpha2] at h_prod
    have hsq_eq : (t16 * v * alpha3 v) ^ 2 = 1 := by
      have hsq2 : (t16 * v * alpha3 v) ^ 2 =
          (t16 * t16) * (v * alpha3 v * alpha3 v * v) := by ring
      rw [hsq2, h_prod]
    have h1 : t16 * v * alpha3 v = 1 := by
      have hdiff : (t16 * v * alpha3 v + 1) ^ 2 = 0 := by
        rw [k16_sq_add, one_pow, hsq_eq, k16_add_self]
      have h0 : t16 * v * alpha3 v + 1 = 0 := by
        rcases k16_mul_eq_zero _ _ (by simpa [sq] using hdiff) with h | h <;> exact h
      have := congrArg (fun z => z + 1) h0
      simpa [add_assoc, k16_add_self] using this
    have h5 := congrArg (fun z => z ^ 5) h1
    rw [one_pow, mul_pow, mul_pow, mul_assoc, ← mul_pow] at h5
    have hv5 : (v * alpha3 v) ^ 5 = 1 := by
      have hv8 : alpha3 v = v ^ 8 := by
        simp only [alpha3_apply]
        ring
      rw [hv8]
      exact k16_pow5_norm v hv0
    rw [hv5, mul_one] at h5
    exact k16_t_pow5_ne h5

end OMA.S_mo_385780.Proof

theorem OMA.solution : type_of% @OMA.S_mo_385780.main :=
  ⟨OMA.S_mo_385780.Proof.R4, OMA.S_mo_385780.Proof.r4Ring,
    ⟨OMA.S_mo_385780.Proof.phi_equiv⟩, OMA.S_mo_385780.Proof.r4_no_involution⟩
