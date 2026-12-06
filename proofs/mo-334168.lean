import OMAStatements.S_mo_334168


namespace MO334168

universe u

abbrev Base := ULift.{u} (ZMod 2)
abbrev K := RatFunc Base
abbrev Degree := ℤ × ℤ
abbrev Torus := Degree →₀ K

noncomputable def parameter : K := algebraMap (Polynomial Base) K Polynomial.X

def determinant (a b : Degree) : ℤ := a.1 * b.2 - a.2 * b.1

theorem determinant_add_left (a b c : Degree) :
    determinant (a + b) c = determinant a c + determinant b c := by
  simp [determinant]
  ring

theorem determinant_add_right (a b c : Degree) :
    determinant a (b + c) = determinant a b + determinant a c := by
  simp [determinant]
  ring

noncomputable def basisVector (a : Degree) : Torus := Finsupp.single a 1

noncomputable def twistedMul : Torus →ₗ[K] Torus →ₗ[K] Torus :=
  Finsupp.llift (Torus →ₗ[K] Torus) K K Degree fun a =>
    Finsupp.llift Torus K K Degree fun b =>
      parameter ^ determinant a b • basisVector (a + b)

theorem twistedMul_basis (a b : Degree) :
    twistedMul (basisVector a) (basisVector b) =
      parameter ^ determinant a b • basisVector (a + b) := by
  simp only [twistedMul, basisVector, Finsupp.llift_apply, Finsupp.lift_apply,
    Finsupp.sum_single_index, zero_smul, one_smul]

theorem parameter_ne_zero : parameter ≠ 0 := by
  intro h
  exact Polynomial.X_ne_zero (IsFractionRing.injective (Polynomial Base) K
    (h.trans (map_zero _).symm))

theorem twistedMul_basis_assoc (a b c : Degree) :
    twistedMul (twistedMul (basisVector a) (basisVector b)) (basisVector c) =
      twistedMul (basisVector a) (twistedMul (basisVector b) (basisVector c)) := by
  rw [twistedMul_basis a b, twistedMul_basis b c]
  simp only [map_smul, LinearMap.smul_apply, twistedMul_basis, smul_smul]
  rw [← zpow_add₀ parameter_ne_zero, ← zpow_add₀ parameter_ne_zero, add_assoc,
    determinant_add_left, determinant_add_right]
  congr 2
  abel

theorem single_eq_smul_basis (a : Degree) (r : K) :
    Finsupp.single a r = r • basisVector a := by
  simp [basisVector, Finsupp.smul_single]

theorem twistedMul_assoc (x y z : Torus) :
    twistedMul (twistedMul x y) z = twistedMul x (twistedMul y z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | single b s =>
          induction z using Finsupp.induction_linear with
          | zero => simp
          | add z₁ z₂ h₁ h₂ =>
              simp only [map_add, h₁, h₂]
          | single c t =>
              simp only [single_eq_smul_basis, map_smul, LinearMap.smul_apply,
                twistedMul_basis_assoc]

noncomputable def constantCoeff : Torus →ₗ[K] K := Finsupp.lapply 0

theorem constantCoeff_basis (a : Degree) :
    constantCoeff (basisVector a) = if a = 0 then 1 else 0 := by
  simp [constantCoeff, basisVector, Finsupp.single_apply]

theorem constantCoeff_mul_basis_comm (a b : Degree) :
    constantCoeff (twistedMul (basisVector a) (basisVector b)) =
      constantCoeff (twistedMul (basisVector b) (basisVector a)) := by
  simp only [twistedMul_basis, map_smul, constantCoeff_basis]
  rw [add_comm b a]
  split_ifs with h
  · have hb : b = -a := calc
      b = -a + (a + b) := by abel
      _ = -a := by simp [h]
    subst b
    have hab : determinant a (-a) = 0 := by simp [determinant]; ring
    have hba : determinant (-a) a = 0 := by simp [determinant]; ring
    rw [hab, hba]
  · simp

theorem constantCoeff_mul_comm (x y : Torus) :
    constantCoeff (twistedMul x y) = constantCoeff (twistedMul y x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | single b s =>
          simp only [single_eq_smul_basis, map_smul, LinearMap.smul_apply,
            constantCoeff_mul_basis_comm (a := a) (b := b), smul_smul, mul_comm r s]

theorem constantCoeff_square (x : Torus) :
    constantCoeff (twistedMul x x) = constantCoeff x * constantCoeff x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy,
        constantCoeff_mul_comm y x, add_mul, mul_add, mul_comm (constantCoeff y) (constantCoeff x)]
      calc
        _ = constantCoeff x * constantCoeff x + constantCoeff y * constantCoeff y := by
          rw [add_assoc, ← add_assoc (constantCoeff (twistedMul x y)),
            CharTwo.add_self_eq_zero, zero_add]
        _ = _ := by
          rw [add_assoc, ← add_assoc (constantCoeff x * constantCoeff y),
            CharTwo.add_self_eq_zero, zero_add]
  | single a r =>
      simp only [single_eq_smul_basis, map_smul, LinearMap.smul_apply,
        twistedMul_basis, constantCoeff_basis]
      have hdet : determinant a a = 0 := by simp [determinant, mul_comm]
      have hzero : a + a = 0 ↔ a = 0 := by
        rcases a with ⟨i, j⟩
        simp only [Prod.mk_add_mk, Prod.zero_eq_mk, Prod.mk.injEq]
        omega
      simp only [hdet, zpow_zero, one_smul, hzero]
      split_ifs <;> simp

noncomputable abbrev ZeroConstant := LinearMap.ker constantCoeff

noncomputable def restrictedSquare (x : ZeroConstant) : ZeroConstant :=
  ⟨twistedMul x x, by
    change constantCoeff (twistedMul x x) = 0
    rw [constantCoeff_square]
    have hx : constantCoeff x = 0 := x.property
    rw [hx, zero_mul]⟩

noncomputable def torusBracket (x y : ZeroConstant) : ZeroConstant :=
  ⟨twistedMul x y - twistedMul y x, by
    change constantCoeff (twistedMul x y - twistedMul y x) = 0
    rw [map_sub, constantCoeff_mul_comm (x : Torus) y, sub_self]⟩

noncomputable instance : LieRing ZeroConstant where
  bracket := torusBracket
  add_lie x y z := by
    apply Subtype.ext
    change twistedMul (↑x + ↑y) ↑z - twistedMul ↑z (↑x + ↑y) =
      (twistedMul ↑x ↑z - twistedMul ↑z ↑x) + (twistedMul ↑y ↑z - twistedMul ↑z ↑y)
    simp only [map_add, LinearMap.add_apply]
    abel
  lie_add x y z := by
    apply Subtype.ext
    change twistedMul ↑x (↑y + ↑z) - twistedMul (↑y + ↑z) ↑x =
      (twistedMul ↑x ↑y - twistedMul ↑y ↑x) + (twistedMul ↑x ↑z - twistedMul ↑z ↑x)
    simp only [map_add, LinearMap.add_apply]
    abel
  lie_self x := by
    apply Subtype.ext
    exact sub_self _
  leibniz_lie x y z := by
    apply Subtype.ext
    change twistedMul ↑x (twistedMul ↑y ↑z - twistedMul ↑z ↑y) -
      twistedMul (twistedMul ↑y ↑z - twistedMul ↑z ↑y) ↑x =
      (twistedMul (twistedMul ↑x ↑y - twistedMul ↑y ↑x) ↑z -
        twistedMul ↑z (twistedMul ↑x ↑y - twistedMul ↑y ↑x)) +
      (twistedMul ↑y (twistedMul ↑x ↑z - twistedMul ↑z ↑x) -
        twistedMul (twistedMul ↑x ↑z - twistedMul ↑z ↑x) ↑y)
    simp only [map_sub, LinearMap.sub_apply, twistedMul_assoc]
    abel

noncomputable instance : LieAlgebra K ZeroConstant where
  lie_smul c x y := by
    apply Subtype.ext
    change twistedMul ↑x (c • ↑y) - twistedMul (c • ↑y) ↑x = c • (twistedMul ↑x ↑y - twistedMul ↑y ↑x)
    simp only [map_smul, LinearMap.smul_apply, smul_sub]

theorem restrictedSquare_smul (c : K) (x : ZeroConstant) :
    restrictedSquare (c • x) = c ^ 2 • restrictedSquare x := by
  apply Subtype.ext
  change twistedMul (c • ↑x) (c • ↑x) = c ^ 2 • (twistedMul ↑x ↑x)
  simp only [map_smul, LinearMap.smul_apply, smul_smul, pow_two]

theorem torus_add_self (x : Torus) : x + x = 0 := by
  ext a
  exact CharTwo.add_self_eq_zero (x a)

theorem restrictedSquare_add (x y : ZeroConstant) :
    restrictedSquare (x + y) = restrictedSquare x + restrictedSquare y + ⁅y, x⁆ := by
  apply Subtype.ext
  change twistedMul (↑x + ↑y) (↑x + ↑y) = twistedMul ↑x ↑x + twistedMul ↑y ↑y + (twistedMul ↑y ↑x - twistedMul ↑x ↑y)
  simp only [map_add, LinearMap.add_apply]
  have h := torus_add_self (twistedMul ↑x ↑y)
  rw [sub_eq_add_neg, ← eq_neg_of_add_eq_zero_left h]
  abel

theorem restrictedSquare_bracket (x y : ZeroConstant) :
    ⁅restrictedSquare x, y⁆ = ⁅x, ⁅x, y⁆⁆ := by
  apply Subtype.ext
  change twistedMul (twistedMul ↑x ↑x) ↑y - twistedMul ↑y (twistedMul ↑x ↑x) =
    twistedMul ↑x (twistedMul ↑x ↑y - twistedMul ↑y ↑x) -
      twistedMul (twistedMul ↑x ↑y - twistedMul ↑y ↑x) ↑x
  simp only [map_sub, LinearMap.sub_apply, twistedMul_assoc]
  let a := twistedMul x (twistedMul x y)
  let b := twistedMul y (twistedMul x x)
  let c := twistedMul x (twistedMul y x)
  change a - b = a - c - (c - b)
  have neg_b : -b = b := (eq_neg_of_add_eq_zero_left (torus_add_self b)).symm
  have neg_c : -c = c := (eq_neg_of_add_eq_zero_left (torus_add_self c)).symm
  have neg_cb : -(c + b) = c + b :=
    (eq_neg_of_add_eq_zero_left (torus_add_self (c + b))).symm
  simp only [sub_eq_add_neg, neg_b, neg_c, neg_cb]
  calc
    a + b = (a + b) + (c + c) := by rw [torus_add_self, add_zero]
    _ = _ := by abel

end MO334168


namespace MO334168

open OMA.S_mo_334168 LieAlgebra PolynomialModule

private theorem jacobson_two (x y : ZeroConstant) :
    jacobsonSummand K 2 ZeroConstant x y 1 = ⁅y, x⁆ := by
  simp [jacobsonSummand, adTxAddY, adLinear, PolynomialModule.coeffLinearEquiv,
    Finsupp.lmapDomain_apply]

noncomputable instance : RestrictedLieAlgebra K 2 ZeroConstant where
  pOp := restrictedSquare
  pOp_smul := restrictedSquare_smul
  pOp_ad x := by
    apply LinearMap.ext
    intro y
    simpa only [pow_two, Module.End.mul_apply, LieAlgebra.ad_apply] using
      restrictedSquare_bracket x y
  pOp_add x y := by
    have h : Finset.Icc 1 (2 - 1) = ({1} : Finset ℕ) := by decide
    rw [h, Finset.sum_singleton, jacobson_two]
    exact restrictedSquare_add x y

end MO334168


namespace MO334168

universe u

theorem determinant_swap (a b : Degree) : determinant b a = -determinant a b := by
  simp only [determinant]
  ring

theorem parameter_intDegree_zpow (n : ℤ) : (parameter ^ n).intDegree = n := by
  have hp : parameter.intDegree = 1 := by
    rw [parameter, RatFunc.intDegree_polynomial, Polynomial.natDegree_X]
    rfl
  have hn (m : ℕ) : (parameter ^ m).intDegree = (m : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ parameter_ne_zero)
          parameter_ne_zero, ih, hp]
        push_cast
        rfl
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hn m
  | negSucc m =>
      rw [zpow_negSucc, RatFunc.intDegree_inv, hn]
      rfl

noncomputable def bracketCoefficient (d : ℤ) : K := parameter ^ d - parameter ^ (-d)

theorem bracketCoefficient_ne_zero {d : ℤ} (h : d ≠ 0) : bracketCoefficient d ≠ 0 := by
  intro hz
  have hd := congrArg RatFunc.intDegree (sub_eq_zero.mp hz)
  rw [parameter_intDegree_zpow, parameter_intDegree_zpow] at hd
  omega

theorem bracketCoefficient_degree_pos {d : ℤ} (hd : 0 < d) :
    (bracketCoefficient.{u} d).intDegree = d := by
  let n := (2*d).toNat
  have hn : (n : ℤ) = 2*d := Int.toNat_of_nonneg (by omega)
  have hf : bracketCoefficient d = (parameter ^ (-d)) * (parameter ^ n - 1) := by
    rw [bracketCoefficient, mul_sub, mul_one, ← zpow_natCast parameter n,
      ← zpow_add₀ parameter_ne_zero, hn, show -d + 2*d = d by omega]
  have hmap : parameter.{u} ^ n - 1 =
      algebraMap (Polynomial Base.{u}) K.{u} (Polynomial.X ^ n - Polynomial.C 1) := by
    rw [map_sub, map_pow, Polynomial.C_1, map_one]
    rfl
  have hpoly : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial Base.{u}).natDegree = n :=
    Polynomial.natDegree_X_pow_sub_C
  rw [hf, RatFunc.intDegree_mul (zpow_ne_zero _ parameter_ne_zero), parameter_intDegree_zpow,
    hmap, RatFunc.intDegree_polynomial, hpoly, hn]
  · omega
  · intro h
    exact bracketCoefficient_ne_zero (ne_of_gt hd) (by rw [hf, h, mul_zero])

theorem bracketCoefficient_degree {d : ℤ} (hd : d ≠ 0) :
    (bracketCoefficient d).intDegree = |d| := by
  by_cases hp : 0 < d
  · rw [bracketCoefficient_degree_pos hp, abs_of_pos hp]
  · have hn : 0 < -d := by omega
    have h : bracketCoefficient d = -bracketCoefficient (-d) := by
      simp only [bracketCoefficient, neg_neg, neg_sub]
    rw [h, RatFunc.intDegree_neg, bracketCoefficient_degree_pos hn, abs_of_neg (by omega)]

noncomputable def lieBasis (a : Degree) (h : a ≠ 0) : ZeroConstant :=
  ⟨basisVector a, by
    change constantCoeff (basisVector a) = 0
    simp [constantCoeff_basis, h]⟩

theorem lieBasis_bracket (a b : Degree) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a + b ≠ 0) :
    ⁅lieBasis a ha, lieBasis b hb⁆ =
      bracketCoefficient (determinant a b) • lieBasis (a + b) hab := by
  apply Subtype.ext
  change twistedMul (basisVector a) (basisVector b) -
    twistedMul (basisVector b) (basisVector a) =
      bracketCoefficient (determinant a b) • basisVector (a + b)
  rw [twistedMul_basis, twistedMul_basis, add_comm b a, determinant_swap a b,
    bracketCoefficient, sub_smul]

theorem basis_mem_of_nonparallel (I : LieIdeal K ZeroConstant) {a b : Degree}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : determinant a b ≠ 0)
    (hmem : lieBasis a ha ∈ I) : lieBasis b hb ∈ I := by
  have heq : a + (b - a) = b := by abel
  have hsum : a + (b - a) ≠ 0 := by rw [heq]; exact hb
  have hdet : determinant a (b - a) = determinant a b := by
    simp only [determinant, Prod.fst_sub, Prod.snd_sub]
    ring
  have hc : b - a ≠ 0 := by
    intro hz
    rw [hz] at hdet
    exact hab (by simpa [determinant] using hdet.symm)
  have hbr := lie_mem_left K ZeroConstant I (lieBasis a ha) (lieBasis (b - a) hc) hmem
  rw [lieBasis_bracket _ _ _ _ hsum, hdet] at hbr
  have hz := bracketCoefficient_ne_zero hab
  have hm := I.smul_mem (bracketCoefficient (determinant a b))⁻¹ hbr
  rw [smul_smul, inv_mul_cancel₀ hz, one_smul] at hm
  have hL : lieBasis (a + (b - a)) hsum = lieBasis b hb :=
    Subtype.ext (congrArg basisVector heq)
  rwa [hL] at hm

theorem diagonal_eigenvector {v a : Degree} (hv : v ≠ 0) (ha : a ≠ 0)
    (hd : determinant v a ≠ 0) :
    ⁅lieBasis (-v) (neg_ne_zero.mpr hv), ⁅lieBasis v hv, lieBasis a ha⁆⁆ =
      -(bracketCoefficient (determinant v a) ^ 2) • lieBasis a ha := by
  have hva : v + a ≠ 0 := by
    intro h
    have h' : a = -v := calc
      a = -v + (v + a) := by abel
      _ = -v := by simp [h]
    apply hd
    rw [h']
    simp [determinant]
    ring
  have heq : -v + (v + a) = a := by abel
  have hsum : -v + (v + a) ≠ 0 := by rw [heq]; exact ha
  have hdet : determinant (-v) (v + a) = -determinant v a := by
    simp [determinant]
    ring
  have hb : lieBasis (-v + (v + a)) hsum = lieBasis a ha :=
    Subtype.ext (congrArg basisVector heq)
  have hc : bracketCoefficient (-determinant v a) = -bracketCoefficient (determinant v a) := by
    simp only [bracketCoefficient, neg_neg, neg_sub]
  rw [lieBasis_bracket _ _ _ _ hva, lie_smul, lieBasis_bracket _ _ _ _ hsum,
    hdet, hb, hc, smul_smul, mul_neg, pow_two]

theorem diagonal_eigenvalue_degree {d : ℤ} (hd : d ≠ 0) :
    (-(bracketCoefficient d ^ 2)).intDegree = 2 * |d| := by
  have hn := bracketCoefficient_ne_zero hd
  rw [RatFunc.intDegree_neg, pow_two, RatFunc.intDegree_mul hn hn,
    bracketCoefficient_degree hd]
  omega

end MO334168


namespace MO334168

theorem exists_direction_first (S : Finset Degree) :
    ∃ v : Degree, v.1 = 1 ∧ ∀ a ∈ S, a ≠ 0 → determinant v a ≠ 0 := by
  let n := S.sup fun a => a.2.natAbs
  refine ⟨(1, (n : ℤ) + 1), rfl, ?_⟩
  intro a ha hne heq
  have hb : a.2.natAbs ≤ n := Finset.le_sup (f := fun a => a.2.natAbs) ha
  have he : a.2 = ((n : ℤ) + 1) * a.1 := by
    simpa [determinant, sub_eq_zero] using heq
  by_cases hz : a.1 = 0
  · have hy : a.2 = 0 := by simp [he, hz]
    exact hne (Prod.ext hz hy)
  · have habs : a.2.natAbs = (n + 1) * a.1.natAbs := by
      have hcast : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by norm_num
      rw [he, Int.natAbs_mul, hcast, Int.natAbs_natCast]
    have hn : n + 1 ≤ (n + 1) * a.1.natAbs :=
      Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hz)
    omega

theorem exists_direction (S : Finset Degree) :
    ∃ v : Degree, v ≠ 0 ∧ ∀ a ∈ S, a ≠ 0 → determinant v a ≠ 0 := by
  obtain ⟨v, hv, h⟩ := exists_direction_first S
  exact ⟨v, fun hzero => by simp [hzero] at hv, h⟩

theorem exists_positive_shift (S : Finset Degree) :
    ∃ w : Degree, w ≠ 0 ∧
      ∀ a ∈ S, a ≠ 0 → determinant w a ≠ 0 ∧ 0 < (w + a).1 := by
  obtain ⟨v, hv, h⟩ := exists_direction_first S
  let n := S.sup fun a => a.1.natAbs
  let k : ℤ := (n : ℤ) + 1
  let w : Degree := (k * v.1, k * v.2)
  have hk : 0 < k := by dsimp [k]; omega
  have hw : w.1 = k := by simp [w, hv]
  refine ⟨w, ?_, ?_⟩
  · intro hzero
    have hz : w.1 = 0 := congrArg Prod.fst hzero
    omega
  · intro a ha hne
    have hd : determinant w a = k * determinant v a := by
      simp only [w, determinant]
      ring
    constructor
    · rw [hd]
      exact mul_ne_zero (ne_of_gt hk) (h a ha hne)
    · have hbound : a.1.natAbs ≤ n := Finset.le_sup (f := fun a => a.1.natAbs) ha
      change 0 < w.1 + a.1
      rw [hw]
      dsimp [k]
      omega

theorem all_basis_mem (I : LieIdeal K ZeroConstant) {a : Degree}
    (ha : a ≠ 0) (hmem : lieBasis a ha ∈ I) (b : Degree) (hb : b ≠ 0) :
    lieBasis b hb ∈ I := by
  obtain ⟨v, hv, h⟩ := exists_direction {a, b}
  have hva := h a (by simp) ha
  have hvb := h b (by simp) hb
  have hav : determinant a v ≠ 0 := by
    rw [determinant_swap v a]
    exact neg_ne_zero.mpr hva
  exact basis_mem_of_nonparallel I hv hb hvb
    (basis_mem_of_nonparallel I ha hv hav hmem)

noncomputable def extendedBasis (a : Degree) : ZeroConstant :=
  if h : a ≠ 0 then lieBasis a h else 0

theorem support_ne_zero (x : ZeroConstant) {a : Degree} (ha : a ∈ x.val.support) : a ≠ 0 := by
  rintro rfl
  have hx : x.val 0 = 0 := x.property
  exact (Finsupp.mem_support_iff.mp ha) hx

theorem basis_expansion (x : ZeroConstant) :
    ∑ a ∈ x.val.support, x.val a • extendedBasis a = x := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  have h : ∀ a ∈ x.val.support, ((x.val a • extendedBasis a : ZeroConstant) : Torus) =
      Finsupp.single a (x.val a) := by
    intro a ha
    rw [extendedBasis, dif_pos (support_ne_zero x ha), single_eq_smul_basis]
    rfl
  rw [Finset.sum_congr rfl h]
  exact Finsupp.sum_single x.val

theorem ideal_eq_top_of_basis (I : LieIdeal K ZeroConstant) {a : Degree}
    (ha : a ≠ 0) (hmem : lieBasis a ha ∈ I) : I = ⊤ := by
  apply top_unique
  intro x _
  rw [← basis_expansion x]
  apply I.sum_mem
  intro b hb
  have h := support_ne_zero x hb
  rw [extendedBasis, dif_pos h]
  exact I.smul_mem _ (all_basis_mem I ha hmem b h)

theorem exists_separating_direction (S : Finset Degree) :
    ∃ v : Degree, v ≠ 0 ∧
      (∀ a ∈ S, a ≠ 0 → determinant v a ≠ 0) ∧
      ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ≠ -b → |determinant v a| ≠ |determinant v b| := by
  let pairs := S ×ˢ S
  let sums := pairs.image fun p => p.1 + p.2
  let diffs := pairs.image fun p => p.1 - p.2
  obtain ⟨v, hv, h⟩ := exists_direction (S ∪ sums ∪ diffs)
  refine ⟨v, hv, fun a ha => h a (by simp [ha]), ?_⟩
  intro a ha b hb hab hneg heq
  have smem : a + b ∈ sums := Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have dmem : a - b ∈ diffs := Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have hsum : a + b ≠ 0 := fun hzero => hneg (eq_neg_of_add_eq_zero_left hzero)
  have hdiff : a - b ≠ 0 := fun hzero => hab (sub_eq_zero.mp hzero)
  have hs := h (a + b) (by simp [smem]) hsum
  have hd := h (a - b) (by simp [dmem]) hdiff
  rw [determinant_add_right] at hs
  have hsub : determinant v (a - b) = determinant v a - determinant v b := by
    simp [determinant]
    ring
  rw [hsub] at hd
  by_cases ha' : 0 ≤ determinant v a
  · rw [abs_of_nonneg ha'] at heq
    by_cases hb' : 0 ≤ determinant v b
    · rw [abs_of_nonneg hb'] at heq
      omega
    · rw [abs_of_neg (not_le.mp hb')] at heq
      omega
  · rw [abs_of_neg (not_le.mp ha')] at heq
    by_cases hb' : 0 ≤ determinant v b
    · rw [abs_of_nonneg hb'] at heq
      omega
    · rw [abs_of_neg (not_le.mp hb')] at heq
      omega

end MO334168


namespace MO334168

open LieAlgebra

private theorem isolateEigen (I : LieIdeal K ZeroConstant)
    (D : ZeroConstant →ₗ[K] ZeroConstant)
    (hstable : ∀ x ∈ I, D x ∈ I)
    (e : Degree → ZeroConstant) (value : Degree → K) (S : Finset Degree)
    (he : ∀ a ∈ S, D (e a) = value a • e a)
    (hsep : Set.InjOn value S) {a : Degree} (ha : a ∈ S)
    (c : Degree → K) (hc : c a ≠ 0)
    (hmem : ∑ b ∈ S, c b • e b ∈ I) : e a ∈ I := by
  induction S using Finset.strongInductionOn generalizing c
  rename_i S ih
  by_cases hsingle : S = {a}
  · subst S
    rw [Finset.sum_singleton] at hmem
    have h := I.smul_mem (c a)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  · obtain ⟨b, hb, hba⟩ : ∃ b ∈ S, b ≠ a := by
      by_contra! h
      apply hsingle
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨h x, fun hx => hx.symm ▸ ha⟩
    let c' : Degree → K := fun i => c i * (value i - value b)
    have hD := hstable _ hmem
    have h' := I.sub_mem hD (I.smul_mem (value b) hmem)
    have hexpand :
        D (∑ i ∈ S, c i • e i) - value b • ∑ i ∈ S, c i • e i =
          ∑ i ∈ S, c' i • e i := by
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, he i hi]
      simp only [c', smul_smul, mul_sub, sub_smul, mul_comm (value b) (c i)]
    rw [hexpand, ← Finset.sum_erase_add _ _ hb] at h'
    simp only [c', sub_self, mul_zero, zero_smul, add_zero] at h'
    refine ih (S.erase b) (Finset.erase_ssubset hb) ?_ ?_ ?_ c' ?_ h'
    · intro i hi
      exact he i (Finset.mem_of_mem_erase hi)
    · intro i hi j hj
      exact hsep (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hj)
    · exact Finset.mem_erase.mpr ⟨Ne.symm hba, ha⟩
    · exact mul_ne_zero hc (sub_ne_zero.mpr (fun h => hba (hsep ha hb h).symm))

theorem ideal_eq_top_of_nonzero (I : LieIdeal K ZeroConstant) (x : ZeroConstant)
    (hx : x ≠ 0) (hxI : x ∈ I) : I = ⊤ := by
  let S := x.val.support
  have hs : S.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro h
    exact hx (Subtype.ext h)
  obtain ⟨a, ha⟩ := hs
  obtain ⟨w, hw, hshift⟩ := exists_positive_shift S
  let A := S.image (w + ·)
  obtain ⟨v, hv, hdir, hsep⟩ := exists_separating_direction A
  have hpos (b : Degree) (hb : b ∈ S) : 0 < (w + b).1 :=
    (hshift b hb (support_ne_zero x hb)).2
  have hn (b : Degree) (hb : b ∈ S) : w + b ≠ 0 := by
    intro h
    simpa [h] using hpos b hb
  have hA (b : Degree) (hb : b ∈ S) : w + b ∈ A :=
    Finset.mem_image_of_mem _ hb
  let D := (ad K ZeroConstant (lieBasis (-v) (neg_ne_zero.mpr hv))).comp
    (ad K ZeroConstant (lieBasis v hv))
  let e : Degree → ZeroConstant := fun b => extendedBasis (w + b)
  let value : Degree → K := fun b => -(bracketCoefficient (determinant v (w + b)) ^ 2)
  let c : Degree → K := fun b => x.val b * bracketCoefficient (determinant w b)
  have he (b : Degree) (hb : b ∈ S) : D (e b) = value b • e b := by
    simp only [D, e, value, extendedBasis, dif_pos (hn b hb), LinearMap.comp_apply, ad_apply]
    exact diagonal_eigenvector hv (hn b hb) (hdir _ (hA b hb) (hn b hb))
  have hinj : Set.InjOn value S := by
    intro b hb d hd heq
    have hdeg := congrArg RatFunc.intDegree heq
    change (-(bracketCoefficient (determinant v (w+b)) ^ 2)).intDegree =
      (-(bracketCoefficient (determinant v (w+d)) ^ 2)).intDegree at hdeg
    rw [diagonal_eigenvalue_degree (hdir _ (hA b hb) (hn b hb)),
      diagonal_eigenvalue_degree (hdir _ (hA d hd) (hn d hd))] at hdeg
    by_contra hbd
    have hc : w + b ≠ w + d := fun h => hbd (add_left_cancel h)
    have hneg : w + b ≠ -(w + d) := by
      intro h
      have hh := congrArg Prod.fst h
      change (w+b).1 = -(w+d).1 at hh
      have hp := hpos b hb
      have hq := hpos d hd
      omega
    exact hsep _ (hA b hb) _ (hA d hd) hc hneg (by omega)
  have hsum : ∑ b ∈ S, c b • e b ∈ I := by
    have hbr := lie_mem_right K ZeroConstant I (lieBasis w hw) x hxI
    rw [← basis_expansion x, lie_sum] at hbr
    have hh : (∑ b ∈ S, ⁅lieBasis w hw, x.val b • extendedBasis b⁆) =
        ∑ b ∈ S, c b • e b := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [e, c, extendedBasis, dif_pos (support_ne_zero x hb), dif_pos (hn b hb),
        lie_smul, lieBasis_bracket _ _ _ _ (hn b hb), smul_smul]
    rwa [hh] at hbr
  have hc : c a ≠ 0 := mul_ne_zero (Finsupp.mem_support_iff.mp ha)
    (bracketCoefficient_ne_zero (hshift a ha (support_ne_zero x ha)).1)
  have hstable (z : ZeroConstant) (hz : z ∈ I) : D z ∈ I := by
    change ⁅lieBasis (-v) (neg_ne_zero.mpr hv), ⁅lieBasis v hv, z⁆⁆ ∈ I
    exact lie_mem_right K ZeroConstant I _ _ (lie_mem_right K ZeroConstant I _ _ hz)
  have hm := isolateEigen I D hstable e value S he hinj ha c hc hsum
  change extendedBasis (w+a) ∈ I at hm
  rw [extendedBasis, dif_pos (hn a ha)] at hm
  exact ideal_eq_top_of_basis I (hn a ha) hm

theorem torus_ideal_dichotomy (I : LieIdeal K ZeroConstant) : I = ⊥ ∨ I = ⊤ := by
  by_cases h : ∃ x ∈ I, x ≠ 0
  · obtain ⟨x, hxI, hx⟩ := h
    exact Or.inr (ideal_eq_top_of_nonzero I x hx hxI)
  · left
    apply bot_unique
    intro x hxI
    by_cases hx : x = 0
    · simp [hx]
    · exact (h ⟨x, hxI, hx⟩).elim

theorem torus_not_abelian : ¬ IsLieAbelian ZeroConstant := by
  intro h
  let a : Degree := (1, 0)
  let b : Degree := (0, 1)
  have ha : a ≠ 0 := by decide
  have hb : b ≠ 0 := by decide
  have hab : a + b ≠ 0 := by decide
  have hd : determinant a b = 1 := by decide
  have hzero := h.trivial (lieBasis a ha) (lieBasis b hb)
  rw [lieBasis_bracket _ _ _ _ hab, hd] at hzero
  have hz := congrArg (fun z : ZeroConstant => z.val (a+b)) hzero
  change (bracketCoefficient 1 • basisVector (a+b) : Torus) (a+b) = 0 at hz
  have hc : bracketCoefficient 1 = 0 := by
    simpa [basisVector, Finsupp.smul_single] using hz
  exact bracketCoefficient_ne_zero (by decide : (1 : ℤ) ≠ 0) hc

end MO334168


namespace MO334168

private theorem twistedMul_apply (x y : Torus) (k : Degree) :
    twistedMul x y k =
      ∑ a ∈ x.support, ∑ b ∈ y.support,
        if a + b = k then x a * (y b * parameter ^ determinant a b) else 0 := by
  classical
  simp only [twistedMul, Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum,
    LinearMap.smul_apply, LinearMap.sum_apply, Finsupp.smul_apply, Finset.sum_apply',
    basisVector, Finsupp.single_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  split_ifs <;> simp

structure Leading (v : Degree) (x : Torus) (a : Degree) : Prop where
  nonzero : x a ≠ 0
  positive : 0 < determinant v a
  strict : ∀ b ∈ x.support, b ≠ a → determinant v b < determinant v a

theorem exists_leading (x : ZeroConstant) (hx : x ≠ 0) :
    ∃ v a : Degree, Leading v x.val a := by
  let S := x.val.support
  have hn : S.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro h
    exact hx (Subtype.ext h)
  let diffs := (S ×ˢ S).image fun t => t.1 - t.2
  obtain ⟨v, _, hdir⟩ := exists_direction (S ∪ diffs)
  have hnon (a : Degree) (ha : a ∈ S) : determinant v a ≠ 0 :=
    hdir a (Finset.mem_union_left _ ha) (support_ne_zero x ha)
  have hinj : Set.InjOn (determinant v) S := by
    intro a ha b hb heq
    by_contra hne
    have hm : a-b ∈ diffs :=
      Finset.mem_image.mpr ⟨(a,b), Finset.mem_product.mpr ⟨ha,hb⟩, rfl⟩
    have hd := hdir (a-b) (Finset.mem_union_right _ hm) (sub_ne_zero.mpr hne)
    apply hd
    simp [determinant] at heq ⊢
    linarith only [heq, show v.1 * (a.2 - b.2) = v.1*a.2 - v.1*b.2 by ring,
      show v.2 * (a.1 - b.1) = v.2*a.1 - v.2*b.1 by ring]
  obtain ⟨b, hb⟩ := hn
  have hchoose (w : Degree) (hi : Set.InjOn (determinant w) S)
      (hp : 0 < determinant w b) : ∃ a : Degree, Leading w x.val a := by
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image (determinant w) ⟨b, hb⟩
    refine ⟨a, Finsupp.mem_support_iff.mp ha, hp.trans_le (hmax b hb), ?_⟩
    intro j hj hja
    exact lt_of_le_of_ne (hmax j hj) (fun he => hja (hi hj ha he))
  by_cases hp : 0 < determinant v b
  · obtain ⟨a, h⟩ := hchoose v hinj hp
    exact ⟨v, a, h⟩
  · have hneg (a : Degree) : determinant (-v) a = -determinant v a := by
      simp [determinant]
      ring
    have hpos : 0 < determinant (-v) b := by rw [hneg]; have := hnon b hb; omega
    have hi : Set.InjOn (determinant (-v)) S := by
      intro i hi j hj hh
      simp only [hneg, neg_inj] at hh
      exact hinj hi hj hh
    obtain ⟨a, h⟩ := hchoose (-v) hi hpos
    exact ⟨-v, a, h⟩

theorem leading_square {v a : Degree} {x : Torus} (h : Leading v x a) :
    Leading v (twistedMul x x) (a + a) := by
  classical
  have ha : a ∈ x.support := Finsupp.mem_support_iff.mpr h.nonzero
  have hle (b : Degree) (hb : b ∈ x.support) : determinant v b ≤ determinant v a := by
    by_cases he : b = a
    · simp [he]
    · exact (h.strict b hb he).le
  have hunique (b c : Degree) (hb : b ∈ x.support) (hc : c ∈ x.support)
      (hs : b+c = a+a) : b = a ∧ c = a := by
    have hdet := congrArg (determinant v) hs
    simp only [determinant_add_right] at hdet
    constructor
    · by_contra hn
      have := h.strict b hb hn
      have := hle c hc
      omega
    · by_contra hn
      have := h.strict c hc hn
      have := hle b hb
      omega
  have hcoeff : twistedMul x x (a+a) = x a * x a := by
    rw [twistedMul_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [determinant, mul_comm]
      · intro b hb hba
        simp [show a+b ≠ a+a from fun he => hba (hunique a b ha hb he).2]
      · exact fun hna => (hna ha).elim
    · intro b hb hba
      apply Finset.sum_eq_zero
      intro c hc
      simp [show b+c ≠ a+a from fun he => hba (hunique b c hb hc he).1]
    · exact fun hna => (hna ha).elim
  refine ⟨hcoeff ▸ mul_ne_zero h.nonzero h.nonzero, ?_, ?_⟩
  · rw [determinant_add_right]
    have := h.positive
    omega
  · intro j hj hja
    by_contra! hbad
    have hz : twistedMul x x j = 0 := by
      rw [twistedMul_apply]
      apply Finset.sum_eq_zero
      intro b hb
      apply Finset.sum_eq_zero
      intro c hc
      have hbc : b+c ≠ j := by
        intro he
        have hhigh := hbad
        rw [← he, determinant_add_right, determinant_add_right] at hhigh
        have hba : b = a := by
          by_contra hn
          have := h.strict b hb hn
          have := hle c hc
          omega
        have hca : c = a := by
          by_contra hn
          have := h.strict c hc hn
          have := hle b hb
          omega
        exact hja (by simpa [hba, hca] using he.symm)
      simp [hbc]
    exact (Finsupp.mem_support_iff.mp hj) hz

private def doubledDegree (a : Degree) : ℕ → Degree
  | 0 => a
  | n+1 => doubledDegree a n + doubledDegree a n

open Function in
private theorem leading_iterates {v a : Degree} (x : ZeroConstant) (h : Leading v x.val a) :
    ∀ n : ℕ, Leading v ((restrictedSquare^[n]) x).val (doubledDegree a n)
  | 0 => h
  | n+1 => by
      rw [Function.iterate_succ_apply']
      exact leading_square (leading_iterates x h n)

open Function in
theorem iterates_linearIndependent (x : ZeroConstant) (hx : x ≠ 0) :
    LinearIndependent K fun n : ℕ => (restrictedSquare^[n]) x := by
  classical
  obtain ⟨v, a, h⟩ := exists_leading x hx
  let f : ℕ → ZeroConstant := fun n => (restrictedSquare^[n]) x
  let d := doubledDegree a
  have hlead (n : ℕ) : Leading v (f n).val (d n) := leading_iterates x h n
  have hgrow : StrictMono fun n => determinant v (d n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change determinant v (d n) < determinant v (d n + d n)
    rw [determinant_add_right]
    have := (hlead n).positive
    omega
  apply linearIndependent_iff.mpr
  intro l hl
  by_contra hn
  obtain ⟨m, hm, hmax⟩ := l.support.exists_max_image (fun n => n)
    (Finsupp.support_nonempty_iff.mpr hn)
  have heval := congrArg (fun z : ZeroConstant => z.val (d m)) hl
  rw [Finsupp.linearCombination_apply] at heval
  simp only [Finsupp.sum, Submodule.coe_sum, Finset.sum_apply', Submodule.coe_smul,
    Finsupp.smul_apply, smul_eq_mul] at heval
  change (∑ i ∈ l.support, l i * (f i).val (d m)) = 0 at heval
  rw [Finset.sum_eq_single m] at heval
  · exact mul_ne_zero (Finsupp.mem_support_iff.mp hm) (hlead m).nonzero heval
  · intro j hj hjm
    have hjm' : j < m := lt_of_le_of_ne (hmax j hj) hjm
    have hh := hgrow hjm'
    have hz : (f j).val (d m) = 0 := by
      by_contra hz
      have hmem := Finsupp.mem_support_iff.mpr hz
      have hne : d m ≠ d j := fun he => (ne_of_lt hh) (congrArg (determinant v) he.symm)
      exact (not_lt_of_ge hh.le) ((hlead j).strict (d m) hmem hne)
    rw [hz, mul_zero]
  · exact fun h => (h hm).elim

open OMA.S_mo_334168 Function in
theorem torus_not_pAlgebraic (x : ZeroConstant) (hx : x ≠ 0) :
    ¬ IsPAlgebraic K 2 ZeroConstant x := by
  intro h
  let f : ℕ → ZeroConstant := fun n => (restrictedSquare^[n]) x
  let P := Submodule.span K (Set.range f)
  let _ : Module.Finite K P := h
  let g : ℕ → P := fun n => ⟨f n, Submodule.subset_span (Set.mem_range_self n)⟩
  have hg : LinearIndependent K g :=
    LinearIndependent.of_comp P.subtype (iterates_linearIndependent x hx)
  exact Module.Finite.not_linearIndependent_of_infinite g hg

end MO334168

theorem OMA.solution : type_of% @OMA.S_mo_334168.main := by
  let L := MO334168.ZeroConstant
  refine ⟨MO334168.K, inferInstance, 2, inferInstance, by decide, L,
    inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · exact ⟨MO334168.torus_not_abelian, fun I _ => MO334168.torus_ideal_dichotomy I⟩
  · exact MO334168.torus_not_pAlgebraic
