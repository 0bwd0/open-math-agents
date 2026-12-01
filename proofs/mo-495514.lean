import OMAStatements.S_mo_495514
import Mathlib

/-!
Disproof of `OMA.S_mo_495514.main`.

Counterexample: let `k = 𝔽₂(t)` (`FractionRing (Polynomial (ZMod 2))`) and
`A = k[x, y] / (x^2 - t y^2, x y^2, y^4)`, a 6-dimensional local Artinian `k`-algebra with residue
field `k`. Let `σ : k →+* A` be the standard inclusion (`t ↦ t`) and let `τ : k →+* A` be the
section sending `t ↦ t + y` (well-defined since `y^4 = 0`).

If `φ : A ≃+* A` satisfied `φ ∘ σ = τ`, then `φ(x), φ(y) ∈ 𝔪` and `φ(t) = t + y`. Since
`char(k) = 2`, `(φ x)^2 = (a^2 t + b^2) y^2` and `(φ y)^2 = (d^2 t + e^2) y^2` have no `y^3` term,
where `a, b, d, e ∈ k` are the `x, y` coefficients of `φ(x), φ(y)`. Then
`φ(x)^2 = φ(t) φ(y)^2 = (t + y) (d^2 t + e^2) y^2` has `y^3`-coefficient `d^2 t + e^2 = 0`, which
forces `d = e = 0` (since `t` is not a square in `𝔽₂(t)`), and hence `a^2 t + b^2 = 0`, forcing
`a = b = 0`. Thus `φ(𝔪) ⊆ 𝔪^2`, contradicting surjectivity of `φ` onto `𝔪` (e.g. `y ∉ φ(𝔪)`).
-/

namespace OMA.D_mo_495514

noncomputable section

abbrev K : Type := FractionRing (Polynomial (ZMod 2))

private def t : K := algebraMap (Polynomial (ZMod 2)) K Polynomial.X

private lemma two_eq_zero_K : (2 : K) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc (2 : K) = algebraMap (ZMod 2) K 2 := (map_ofNat (algebraMap (ZMod 2) K) 2).symm
    _ = algebraMap (ZMod 2) K 0 := by rw [h2]
    _ = 0 := map_zero _

private lemma sq_mul_t_add_sq_eq_zero {a b : K} (h : a ^ 2 * t + b ^ 2 = 0) :
    a = 0 ∧ b = 0 := by
  have ha0 : a = 0 := by
    by_contra ha
    have h2 := two_eq_zero_K
    have hsq : t = (b / a) ^ 2 := by
      have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
      have hba : (b / a) ^ 2 * a ^ 2 = b ^ 2 := by field_simp
      have hsub : b ^ 2 = a ^ 2 * t := by
        calc b ^ 2 = b ^ 2 + 2 * (a ^ 2 * t) := by rw [h2, zero_mul, add_zero]
          _ = (a ^ 2 * t + b ^ 2) + a ^ 2 * t := by ring
          _ = 0 + a ^ 2 * t := by rw [h]
          _ = a ^ 2 * t := zero_add _
      apply mul_right_cancel₀ ha2
      rw [hba, hsub, mul_comm]
    obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial (ZMod 2))) (b / a)
    have hq0 : q.1 ≠ 0 := nonZeroDivisors.ne_zero q.2
    have hba : algebraMap (Polynomial (ZMod 2)) K p =
        (b / a) * algebraMap (Polynomial (ZMod 2)) K q.1 := by
      simpa [Algebra.smul_def, mul_comm] using hpq.symm
    have heq_K : algebraMap (Polynomial (ZMod 2)) K (Polynomial.X * q.1 ^ 2) =
        algebraMap (Polynomial (ZMod 2)) K (p ^ 2) := by
      rw [map_mul, map_pow, map_pow, hba]
      calc algebraMap (Polynomial (ZMod 2)) K Polynomial.X *
            (algebraMap (Polynomial (ZMod 2)) K q.1) ^ 2
          = t * (algebraMap (Polynomial (ZMod 2)) K q.1) ^ 2 := rfl
        _ = (b / a) ^ 2 * (algebraMap (Polynomial (ZMod 2)) K q.1) ^ 2 := by rw [← hsq]
        _ = ((b / a) * algebraMap (Polynomial (ZMod 2)) K q.1) ^ 2 := by ring
    have heq_P : Polynomial.X * q.1 ^ 2 = p ^ 2 :=
      IsFractionRing.injective (Polynomial (ZMod 2)) K heq_K
    have hp0 : p ≠ 0 := by
      intro hp
      rw [hp, zero_pow (by decide)] at heq_P
      exact mul_ne_zero Polynomial.X_ne_zero (pow_ne_zero 2 hq0) heq_P
    have hdeg_lhs : (Polynomial.X * q.1 ^ 2).natDegree = 1 + 2 * q.1.natDegree := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hq0),
        Polynomial.natDegree_X, Polynomial.natDegree_pow]
    have hdeg_rhs : (p ^ 2).natDegree = 2 * p.natDegree := Polynomial.natDegree_pow p 2
    rw [heq_P, hdeg_rhs] at hdeg_lhs
    omega
  refine ⟨ha0, ?_⟩
  rw [ha0, zero_pow (by decide), zero_mul, zero_add] at h
  exact sq_eq_zero_iff.mp h

structure A6 : Type where
  c0 : K
  cx : K
  cy : K
  cxy : K
  cy2 : K
  cy3 : K

lemma A6.ext {a b : A6} (h0 : a.c0 = b.c0) (hx : a.cx = b.cx) (hy : a.cy = b.cy)
    (hxy : a.cxy = b.cxy) (hy2 : a.cy2 = b.cy2) (hy3 : a.cy3 = b.cy3) : a = b := by
  cases a; cases b; simp only [A6.mk.injEq]; exact ⟨h0, hx, hy, hxy, hy2, hy3⟩

def add6 (a b : A6) : A6 :=
  ⟨a.c0 + b.c0, a.cx + b.cx, a.cy + b.cy, a.cxy + b.cxy, a.cy2 + b.cy2, a.cy3 + b.cy3⟩

def neg6 (a : A6) : A6 :=
  ⟨-a.c0, -a.cx, -a.cy, -a.cxy, -a.cy2, -a.cy3⟩

def sub6 (a b : A6) : A6 :=
  ⟨a.c0 - b.c0, a.cx - b.cx, a.cy - b.cy, a.cxy - b.cxy, a.cy2 - b.cy2, a.cy3 - b.cy3⟩

def mul6 (a b : A6) : A6 :=
  ⟨ a.c0 * b.c0,
    a.c0 * b.cx + a.cx * b.c0,
    a.c0 * b.cy + a.cy * b.c0,
    a.c0 * b.cxy + a.cxy * b.c0 + a.cx * b.cy + a.cy * b.cx,
    a.c0 * b.cy2 + a.cy2 * b.c0 + a.cy * b.cy + t * a.cx * b.cx,
    a.c0 * b.cy3 + a.cy3 * b.c0 + a.cy * b.cy2 + a.cy2 * b.cy +
      t * (a.cx * b.cxy + a.cxy * b.cx) ⟩

def zero6 : A6 := ⟨0, 0, 0, 0, 0, 0⟩
def one6 : A6 := ⟨1, 0, 0, 0, 0, 0⟩

instance : CommRing A6 where
  add := add6
  add_assoc a b c := by change add6 (add6 a b) c = add6 a (add6 b c); apply A6.ext <;> dsimp [add6] <;> ring
  zero := zero6
  zero_add a := by change add6 zero6 a = a; apply A6.ext <;> dsimp [add6, zero6] <;> ring
  add_zero a := by change add6 a zero6 = a; apply A6.ext <;> dsimp [add6, zero6] <;> ring
  nsmul n a := ⟨n • a.c0, n • a.cx, n • a.cy, n • a.cxy, n • a.cy2, n • a.cy3⟩
  nsmul_zero a := by apply A6.ext <;> exact zero_nsmul _
  nsmul_succ n a := by apply A6.ext <;> exact succ_nsmul _ _
  neg := neg6
  sub := sub6
  sub_eq_add_neg a b := by change sub6 a b = add6 a (neg6 b); apply A6.ext <;> dsimp [sub6, add6, neg6] <;> ring
  zsmul z a := ⟨z • a.c0, z • a.cx, z • a.cy, z • a.cxy, z • a.cy2, z • a.cy3⟩
  zsmul_zero' a := by apply A6.ext <;> exact zero_zsmul _
  zsmul_succ' n a := by
    apply A6.ext <;> (change ((n.succ : ℤ) • _) = _; rw [Int.natCast_succ, add_zsmul, one_zsmul]; rfl)
  zsmul_neg' n a := by
    apply A6.ext <;>
      exact (by change (Int.negSucc n • _) = -((n.succ : ℤ) • _); rw [Int.negSucc_eq, neg_zsmul]; rfl)
  neg_add_cancel a := by change add6 (neg6 a) a = zero6; apply A6.ext <;> dsimp [add6, neg6, zero6] <;> ring
  add_comm a b := by change add6 a b = add6 b a; apply A6.ext <;> dsimp [add6] <;> ring
  mul := mul6
  left_distrib a b c := by change mul6 a (add6 b c) = add6 (mul6 a b) (mul6 a c); apply A6.ext <;> dsimp [mul6, add6] <;> ring
  right_distrib a b c := by change mul6 (add6 a b) c = add6 (mul6 a c) (mul6 b c); apply A6.ext <;> dsimp [mul6, add6] <;> ring
  zero_mul a := by change mul6 zero6 a = zero6; apply A6.ext <;> dsimp [mul6, zero6] <;> ring
  mul_zero a := by change mul6 a zero6 = zero6; apply A6.ext <;> dsimp [mul6, zero6] <;> ring
  mul_assoc a b c := by change mul6 (mul6 a b) c = mul6 a (mul6 b c); apply A6.ext <;> dsimp [mul6] <;> ring
  one := one6
  one_mul a := by change mul6 one6 a = a; apply A6.ext <;> dsimp [mul6, one6] <;> ring
  mul_one a := by change mul6 a one6 = a; apply A6.ext <;> dsimp [mul6, one6] <;> ring
  mul_comm a b := by change mul6 a b = mul6 b a; apply A6.ext <;> dsimp [mul6] <;> ring

@[local simp] lemma zero_c0 : (0 : A6).c0 = 0 := rfl
@[local simp] lemma zero_cx : (0 : A6).cx = 0 := rfl
@[local simp] lemma zero_cy : (0 : A6).cy = 0 := rfl
@[local simp] lemma zero_cxy : (0 : A6).cxy = 0 := rfl
@[local simp] lemma zero_cy2 : (0 : A6).cy2 = 0 := rfl
@[local simp] lemma zero_cy3 : (0 : A6).cy3 = 0 := rfl

@[local simp] lemma one_c0 : (1 : A6).c0 = 1 := rfl
@[local simp] lemma one_cx : (1 : A6).cx = 0 := rfl
@[local simp] lemma one_cy : (1 : A6).cy = 0 := rfl
@[local simp] lemma one_cxy : (1 : A6).cxy = 0 := rfl
@[local simp] lemma one_cy2 : (1 : A6).cy2 = 0 := rfl
@[local simp] lemma one_cy3 : (1 : A6).cy3 = 0 := rfl

@[local simp] lemma add_c0 (a b : A6) : (a + b).c0 = a.c0 + b.c0 := rfl
@[local simp] lemma add_cx (a b : A6) : (a + b).cx = a.cx + b.cx := rfl
@[local simp] lemma add_cy (a b : A6) : (a + b).cy = a.cy + b.cy := rfl
@[local simp] lemma add_cxy (a b : A6) : (a + b).cxy = a.cxy + b.cxy := rfl
@[local simp] lemma add_cy2 (a b : A6) : (a + b).cy2 = a.cy2 + b.cy2 := rfl
@[local simp] lemma add_cy3 (a b : A6) : (a + b).cy3 = a.cy3 + b.cy3 := rfl

@[local simp] lemma sub_c0 (a b : A6) : (a - b).c0 = a.c0 - b.c0 := rfl
@[local simp] lemma sub_cx (a b : A6) : (a - b).cx = a.cx - b.cx := rfl
@[local simp] lemma sub_cy (a b : A6) : (a - b).cy = a.cy - b.cy := rfl
@[local simp] lemma sub_cxy (a b : A6) : (a - b).cxy = a.cxy - b.cxy := rfl
@[local simp] lemma sub_cy2 (a b : A6) : (a - b).cy2 = a.cy2 - b.cy2 := rfl
@[local simp] lemma sub_cy3 (a b : A6) : (a - b).cy3 = a.cy3 - b.cy3 := rfl

@[local simp] lemma mul_c0 (a b : A6) : (a * b).c0 = a.c0 * b.c0 := rfl
@[local simp] lemma mul_cx (a b : A6) : (a * b).cx = a.c0 * b.cx + a.cx * b.c0 := rfl
@[local simp] lemma mul_cy (a b : A6) : (a * b).cy = a.c0 * b.cy + a.cy * b.c0 := rfl
@[local simp] lemma mul_cxy (a b : A6) :
    (a * b).cxy = a.c0 * b.cxy + a.cxy * b.c0 + a.cx * b.cy + a.cy * b.cx := rfl
@[local simp] lemma mul_cy2 (a b : A6) :
    (a * b).cy2 = a.c0 * b.cy2 + a.cy2 * b.c0 + a.cy * b.cy + t * a.cx * b.cx := rfl
@[local simp] lemma mul_cy3 (a b : A6) :
    (a * b).cy3 = a.c0 * b.cy3 + a.cy3 * b.c0 + a.cy * b.cy2 + a.cy2 * b.cy +
      t * (a.cx * b.cxy + a.cxy * b.cx) := rfl

def inc : K →+* A6 where
  toFun c := ⟨c, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by apply A6.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply A6.ext <;> simp

@[local simp] lemma inc_c0 (c : K) : (inc c).c0 = c := rfl
@[local simp] lemma inc_cx (c : K) : (inc c).cx = 0 := rfl
@[local simp] lemma inc_cy (c : K) : (inc c).cy = 0 := rfl
@[local simp] lemma inc_cxy (c : K) : (inc c).cxy = 0 := rfl
@[local simp] lemma inc_cy2 (c : K) : (inc c).cy2 = 0 := rfl
@[local simp] lemma inc_cy3 (c : K) : (inc c).cy3 = 0 := rfl

def res : A6 →+* K where
  toFun a := a.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[local simp] lemma res_apply (a : A6) : res a = a.c0 := rfl

lemma res_comp_inc : res.comp inc = RingHom.id K := by
  ext c; simp

lemma nilpotent_of_c0_eq_zero {m : A6} (hm : m.c0 = 0) : m ^ 4 = 0 := by
  have hm2 : (m ^ 2).c0 = 0 ∧ (m ^ 2).cx = 0 ∧ (m ^ 2).cy = 0 := by
    rw [sq]
    simp [hm]
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq]
  apply A6.ext <;> simp [hm2.1, hm2.2.1, hm2.2.2]

lemma isUnit_iff_c0_ne_zero (a : A6) : IsUnit a ↔ a.c0 ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    intro hc0
    have h1 : (u : A6).c0 * ((u⁻¹ : A6ˣ) : A6).c0 = 1 :=
      congrArg A6.c0 u.mul_inv
    rw [hc0, zero_mul] at h1
    exact zero_ne_one h1
  · intro hc0
    let m : A6 := inc a.c0⁻¹ * (a - inc a.c0)
    have hm0 : m.c0 = 0 := by simp [m]
    have hm4 : m ^ 4 = 0 := nilpotent_of_c0_eq_zero hm0
    let b : A6 := inc a.c0⁻¹ * (1 - m + m ^ 2 - m ^ 3)
    have hmul : a * b = 1 := by
      have ha : a = inc a.c0 * (1 + m) := by
        symm
        calc inc a.c0 * (1 + m) = inc a.c0 + inc a.c0 * (inc a.c0⁻¹ * (a - inc a.c0)) := by ring
          _ = inc a.c0 + (inc (a.c0 * a.c0⁻¹)) * (a - inc a.c0) := by
                rw [map_mul]; ring
          _ = inc a.c0 + 1 * (a - inc a.c0) := by rw [mul_inv_cancel₀ hc0, map_one]
          _ = a := by ring
      calc a * b = (inc a.c0 * inc a.c0⁻¹) * ((1 + m) * (1 - m + m ^ 2 - m ^ 3)) := by
            conv_lhs => rw [ha]
            dsimp [b]; ring
        _ = inc (a.c0 * a.c0⁻¹) * (1 - m ^ 4) := by rw [map_mul]; ring
        _ = 1 * (1 - 0) := by rw [mul_inv_cancel₀ hc0, map_one, hm4]
        _ = 1 := by ring
    exact ⟨⟨a, b, hmul, by rw [mul_comm]; exact hmul⟩, rfl⟩

instance : Nontrivial A6 := ⟨⟨0, 1, fun h => zero_ne_one (congrArg A6.c0 h)⟩⟩

instance : IsLocalRing A6 :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => by
    rw [isUnit_iff_c0_ne_zero, isUnit_iff_c0_ne_zero]
    by_cases h : a.c0 = 0
    · right; simp [h]
    · exact Or.inl h)

instance : Algebra K A6 := RingHom.toAlgebra inc

instance : Module.Finite K A6 := by
  let toVec : A6 → Fin 6 → K := fun a i =>
    match i with
    | 0 => a.c0
    | 1 => a.cx
    | 2 => a.cy
    | 3 => a.cxy
    | 4 => a.cy2
    | 5 => a.cy3
  let e : (Fin 6 → K) ≃ₗ[K] A6 :=
    { toFun := fun v => ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
      invFun := toVec
      left_inv := fun v => by
        ext i
        match i with
        | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
      right_inv := fun a => by apply A6.ext <;> rfl
      map_add' := fun u v => by apply A6.ext <;> rfl
      map_smul' := fun c v => by
        apply A6.ext <;> simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
  exact Module.Finite.equiv e

instance : IsArtinianRing A6 :=
  isArtinian_of_tower K (inferInstance : IsArtinian K A6)

lemma maximalIdeal_eq_ker_res : IsLocalRing.maximalIdeal A6 = RingHom.ker res := by
  ext a
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_c0_ne_zero, not_not,
    RingHom.mem_ker, res_apply]

def resEquiv : IsLocalRing.ResidueField A6 ≃+* K :=
  (Ideal.quotEquivOfEq maximalIdeal_eq_ker_res).trans
    (RingHom.quotientKerEquivOfSurjective (fun c => ⟨inc c, by simp⟩))

lemma resEquiv_comp_residue :
    (resEquiv : IsLocalRing.ResidueField A6 →+* K).comp (IsLocalRing.residue A6) = res := by
  ext a
  rfl

def xA : A6 := ⟨0, 1, 0, 0, 0, 0⟩
def yA : A6 := ⟨0, 0, 1, 0, 0, 0⟩

@[local simp] lemma xA_c0 : xA.c0 = 0 := rfl
@[local simp] lemma xA_cx : xA.cx = 1 := rfl
@[local simp] lemma xA_cy : xA.cy = 0 := rfl
@[local simp] lemma xA_cxy : xA.cxy = 0 := rfl
@[local simp] lemma xA_cy2 : xA.cy2 = 0 := rfl
@[local simp] lemma xA_cy3 : xA.cy3 = 0 := rfl

@[local simp] lemma yA_c0 : yA.c0 = 0 := rfl
@[local simp] lemma yA_cx : yA.cx = 0 := rfl
@[local simp] lemma yA_cy : yA.cy = 1 := rfl
@[local simp] lemma yA_cxy : yA.cxy = 0 := rfl
@[local simp] lemma yA_cy2 : yA.cy2 = 0 := rfl
@[local simp] lemma yA_cy3 : yA.cy3 = 0 := rfl

def tauPoly : Polynomial (ZMod 2) →+* A6 :=
  Polynomial.eval₂RingHom (inc.comp (algebraMap (ZMod 2) K)) (inc t + yA)

lemma res_tauPoly (p : Polynomial (ZMod 2)) :
    res (tauPoly p) = algebraMap (Polynomial (ZMod 2)) K p := by
  change (res.comp tauPoly) p = algebraMap (Polynomial (ZMod 2)) K p
  have hcomp : res.comp tauPoly = algebraMap (Polynomial (ZMod 2)) K := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [tauPoly, IsScalarTower.algebraMap_apply (ZMod 2) (Polynomial (ZMod 2)) K]
    · simp [tauPoly, t]
  exact RingHom.congr_fun hcomp p

def tauK : K →+* A6 :=
  IsLocalization.lift (M := nonZeroDivisors (Polynomial (ZMod 2))) (S := K)
    (g := tauPoly) (fun q => by
      rw [isUnit_iff_c0_ne_zero, ← res_apply, res_tauPoly]
      intro hq
      have hq0 : q.1 = 0 := by
        rwa [map_eq_zero_iff _ (IsFractionRing.injective (Polynomial (ZMod 2)) K)] at hq
      exact nonZeroDivisors.ne_zero q.2 hq0)

lemma tauK_t : tauK t = inc t + yA := by
  change tauK (algebraMap (Polynomial (ZMod 2)) K Polynomial.X) = inc t + yA
  rw [tauK, IsLocalization.lift_eq]
  simp [tauPoly]

lemma res_comp_tauK : res.comp tauK = RingHom.id K := by
  apply IsFractionRing.ringHom_ext (A := Polynomial (ZMod 2))
  intro p
  simp [RingHom.comp_apply, tauK, IsLocalization.lift_eq]
  rw [← res_apply, res_tauPoly]

def sigmaRF : IsLocalRing.ResidueField A6 →+* A6 :=
  inc.comp (resEquiv : IsLocalRing.ResidueField A6 →+* K)

def tauRF : IsLocalRing.ResidueField A6 →+* A6 :=
  tauK.comp (resEquiv : IsLocalRing.ResidueField A6 →+* K)

lemma residue_comp_sigmaRF :
    (IsLocalRing.residue A6).comp sigmaRF = RingHom.id _ := by
  apply RingHom.ext
  intro z
  apply resEquiv.injective
  have h1 : (resEquiv : IsLocalRing.ResidueField A6 →+* K) ((IsLocalRing.residue A6) (sigmaRF z)) =
      res (inc (resEquiv z)) :=
    RingHom.congr_fun resEquiv_comp_residue (sigmaRF z)
  change (resEquiv : IsLocalRing.ResidueField A6 →+* K) ((IsLocalRing.residue A6) (sigmaRF z)) =
    resEquiv z
  rw [h1]
  exact RingHom.congr_fun res_comp_inc (resEquiv z)

lemma residue_comp_tauRF :
    (IsLocalRing.residue A6).comp tauRF = RingHom.id _ := by
  apply RingHom.ext
  intro z
  apply resEquiv.injective
  have h1 : (resEquiv : IsLocalRing.ResidueField A6 →+* K) ((IsLocalRing.residue A6) (tauRF z)) =
      res (tauK (resEquiv z)) :=
    RingHom.congr_fun resEquiv_comp_residue (tauRF z)
  change (resEquiv : IsLocalRing.ResidueField A6 →+* K) ((IsLocalRing.residue A6) (tauRF z)) =
    resEquiv z
  rw [h1]
  exact RingHom.congr_fun res_comp_tauK (resEquiv z)

lemma disproof_impl :
    ¬ (∀ (A : Type) [CommRing A] [IsLocalRing A] [IsArtinianRing A]
      (σ τ : IsLocalRing.ResidueField A →+* A),
      (IsLocalRing.residue A).comp σ = RingHom.id _ →
      (IsLocalRing.residue A).comp τ = RingHom.id _ →
      ∃ φ : A ≃+* A, (φ : A →+* A).comp σ = τ) := by
  intro hmain
  obtain ⟨φ, hφ⟩ := hmain A6 sigmaRF tauRF residue_comp_sigmaRF residue_comp_tauRF
  have hφ_inc : ∀ c : K, φ (inc c) = tauK c := by
    intro c
    have hz := RingHom.congr_fun hφ (resEquiv.symm c)
    simpa [sigmaRF, tauRF] using hz
  have hφ_t : φ (inc t) = inc t + yA := by rw [hφ_inc, tauK_t]
  have hφ_nonunit : ∀ a : A6, a.c0 = 0 → (φ a).c0 = 0 := by
    intro a ha
    by_contra h
    have hu : IsUnit (φ a) := (isUnit_iff_c0_ne_zero _).mpr h
    have ha_u : IsUnit a := by
      rw [← φ.symm_apply_apply a]
      exact φ.symm.toRingHom.isUnit_map hu
    exact ((isUnit_iff_c0_ne_zero a).mp ha_u) ha
  have hx0 : (φ xA).c0 = 0 := hφ_nonunit xA rfl
  have hy0 : (φ yA).c0 = 0 := hφ_nonunit yA rfl
  have hsq_rel : xA ^ 2 = inc t * yA ^ 2 := by
    apply A6.ext <;> simp [sq]
  have hφ_sq := congrArg φ hsq_rel
  rw [map_pow, map_mul, map_pow, hφ_t] at hφ_sq
  have h2K := two_eq_zero_K
  have hsq_shape : ∀ w : A6, w.c0 = 0 →
      w ^ 2 = ⟨0, 0, 0, 0, w.cy ^ 2 + t * w.cx ^ 2, 0⟩ := by
    intro w hw
    rw [sq]
    apply A6.ext <;> simp [hw]
    · have : w.cx * w.cy + w.cy * w.cx = 2 * (w.cx * w.cy) := by ring
      rw [this, h2K, zero_mul]
    · ring
    · have : w.cy * w.cy2 + w.cy2 * w.cy + t * (w.cx * w.cxy + w.cxy * w.cx) =
          2 * (w.cy * w.cy2 + t * (w.cx * w.cxy)) := by ring
      rw [this, h2K, zero_mul]
  rw [hsq_shape _ hx0, hsq_shape _ hy0] at hφ_sq
  have hcy3_eq := congrArg A6.cy3 hφ_sq
  have hcy3_rhs : ((inc t + yA) * ⟨0, 0, 0, 0, (φ yA).cy ^ 2 + t * (φ yA).cx ^ 2, 0⟩).cy3 =
      (φ yA).cy ^ 2 + t * (φ yA).cx ^ 2 := by
    simp
  rw [hcy3_rhs] at hcy3_eq
  dsimp at hcy3_eq
  have hdy : (φ yA).cx = 0 ∧ (φ yA).cy = 0 := by
    apply sq_mul_t_add_sq_eq_zero
    calc (φ yA).cx ^ 2 * t + (φ yA).cy ^ 2 = (φ yA).cy ^ 2 + t * (φ yA).cx ^ 2 := by ring
      _ = 0 := hcy3_eq.symm
  have hcy2_eq := congrArg A6.cy2 hφ_sq
  have hcy2_rhs : ((inc t + yA) * ⟨0, 0, 0, 0, (φ yA).cy ^ 2 + t * (φ yA).cx ^ 2, 0⟩).cy2 = 0 := by
    simp [hdy.1, hdy.2]
  rw [hcy2_rhs] at hcy2_eq
  dsimp at hcy2_eq
  have hdx : (φ xA).cx = 0 ∧ (φ xA).cy = 0 := by
    apply sq_mul_t_add_sq_eq_zero
    calc (φ xA).cx ^ 2 * t + (φ xA).cy ^ 2 = (φ xA).cy ^ 2 + t * (φ xA).cx ^ 2 := by ring
      _ = 0 := hcy2_eq
  have hφ_deg2 : ∀ w : A6, w.c0 = 0 → (φ w).cy = 0 := by
    intro w hw
    have hw_decomp : w = inc w.cx * xA + inc w.cy * yA +
        (inc w.cxy * (xA * yA) + inc w.cy2 * yA ^ 2 + inc w.cy3 * yA ^ 3) := by
      apply A6.ext <;> simp [hw, pow_succ]
    have hmul_zero_cy : ∀ u v : A6, u.c0 = 0 → u.cx = 0 → u.cy = 0 →
        (v * u).cy = 0 := by
      intro u v hu0 _ huy
      simp [hu0, huy]
    have h1 : (φ (inc w.cx * xA)).cy = 0 := by
      rw [map_mul]; exact hmul_zero_cy _ _ hx0 hdx.1 hdx.2
    have h2 : (φ (inc w.cy * yA)).cy = 0 := by
      rw [map_mul]; exact hmul_zero_cy _ _ hy0 hdy.1 hdy.2
    have h3 : (φ (inc w.cxy * (xA * yA))).cy = 0 := by
      rw [map_mul, map_mul]
      simp [hx0, hy0]
    have h4 : (φ (inc w.cy2 * yA ^ 2)).cy = 0 := by
      rw [map_mul, map_pow, sq]
      simp [hy0]
    have h5 : (φ (inc w.cy3 * yA ^ 3)).cy = 0 := by
      rw [map_mul, map_pow, pow_succ, sq]
      simp [hy0]
    have hsum := congrArg (fun z => (φ z).cy) hw_decomp
    rw [map_add, map_add, map_add, map_add] at hsum
    change (φ w).cy = (φ (inc w.cx * xA)).cy + (φ (inc w.cy * yA)).cy +
      ((φ (inc w.cxy * (xA * yA))).cy + (φ (inc w.cy2 * yA ^ 2)).cy +
        (φ (inc w.cy3 * yA ^ 3)).cy) at hsum
    rw [hsum, h1, h2, h3, h4, h5]
    ring
  obtain ⟨u, hu⟩ := φ.surjective yA
  have hu0 : u.c0 = 0 := by
    by_contra hu_ne0
    have hu_unit : IsUnit u := (isUnit_iff_c0_ne_zero u).mpr hu_ne0
    have hy_unit : IsUnit yA := hu ▸ φ.toRingHom.isUnit_map hu_unit
    exact ((isUnit_iff_c0_ne_zero yA).mp hy_unit) rfl
  have hy_cy : yA.cy = 0 := hu ▸ hφ_deg2 u hu0
  have : (1 : K) = 0 := hy_cy
  exact one_ne_zero this

end

end OMA.D_mo_495514

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495514.main) :=
  OMA.D_mo_495514.disproof_impl
