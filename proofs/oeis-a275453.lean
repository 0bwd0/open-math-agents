import OMAStatements.S_oeis_a275453

/-!
Diagonale rationnelle pour A275453. Énoncé de @ColeBallard.
Le corollaire 3 de Bostan et Yurkevich donne cette série comme produit
de Hadamard de deux séries algébriques (https://arxiv.org/abs/2008.12809).
Le changement de résidu et la section des exposants multiples de trois
ci-dessous donnent deux quotients bivariés explicites, dont on multiplie
ensuite les diagonales après la dilatation d'une variable.
-/

namespace A275452Residue

open PowerSeries Finset
noncomputable section

abbrev PS := PowerSeries ℚ


lemma coeff_X_derivative (f : PS) (n : ℕ) :
    coeff n (X * (PowerSeries.derivative ℚ) f) = (n:ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [show (X : PS) = X^1 by simp, coeff_X_pow_mul, coeff_derivative]
    push_cast
    ring

lemma residue_kernel (D : PS) (m : ℕ) :
    coeff m ((D⁻¹)^m + X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(m+1)) = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ m =>
    have hd : X * (PowerSeries.derivative ℚ) ((D⁻¹)^(m+1)) =
        -C ((m+1:ℕ):ℚ) * (X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(m+2)) := by
      rw [derivative_pow,derivative_inv']
      simp only [Nat.add_sub_cancel]
      rw [show ((m+1:ℕ):PS) = C ((m+1:ℕ):ℚ) by simp]
      rw [show m+2 = m+1+1 by omega, pow_succ, pow_succ]
      ring
    have he := congrArg (coeff (m+1)) hd
    rw [coeff_X_derivative] at he
    simp only [neg_mul, map_neg, coeff_C_mul] at he
    have hm : ((m+1:ℕ):ℚ) ≠ 0 := by positivity
    have hz : coeff (m+1) ((D⁻¹)^(m+1)) +
        coeff (m+1) (X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(m+2)) = 0 := by
      apply (mul_eq_zero.mp (show ((m+1:ℕ):ℚ) *
        (coeff (m+1) ((D⁻¹)^(m+1)) +
         coeff (m+1) (X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(m+2))) = 0 by linarith)).resolve_left hm
    simpa only [map_add, Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, if_false] using hz

lemma residue_monomial (D : PS) (hD : constantCoeff D ≠ 0) (k l : ℕ) :
    coeff (k+l) ((X*D)^k * (PowerSeries.derivative ℚ) (X*D) * (D⁻¹)^(k+l+1)) =
      if l = 0 then 1 else 0 := by
  have hDE := PowerSeries.mul_inv_cancel D hD
  have hp : D^k * (D⁻¹)^k = 1 := by rw [←mul_pow,hDE,one_pow]
  have he : (X*D)^k * (PowerSeries.derivative ℚ) (X*D) * (D⁻¹)^(k+l+1) =
      X^k * ((D⁻¹)^l + X * (PowerSeries.derivative ℚ) D * (D⁻¹)^(l+1)) := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul, mul_one]
    rw [mul_pow, show k+l+1 = k+(l+1) by omega, pow_add]
    calc
      _ = X^k * ((D^k*(D⁻¹)^k)*(D*D⁻¹)*(D⁻¹)^l +
          (D^k*(D⁻¹)^k)*X*(PowerSeries.derivative ℚ) D*(D⁻¹)^(l+1)) := by rw [pow_succ]; ring
      _ = _ := by rw [hp,hDE]; ring
  rw [he, Nat.add_comm k l, coeff_X_pow_mul]
  exact residue_kernel D l

theorem coefficient_change (f D : PS) (hD : constantCoeff D ≠ 0) (n : ℕ) :
    coeff n (f.subst (X*D) * (PowerSeries.derivative ℚ) (X*D) * (D⁻¹)^(n+1)) = coeff n f := by
  let U : PS := X*D
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  let J : PS := (PowerSeries.derivative ℚ) U * (D⁻¹)^(n+1)
  rw [mul_assoc]
  change coeff n (f.subst U * J) = coeff n f
  conv_lhs => rw [f.eq_X_pow_mul_shift_add_trunc (n+1)]
  rw [subst_add hU,subst_mul hU,
    subst_pow hU,subst_X hU,add_mul,map_add]
  have hhigh (g : PS) : coeff n (U^(n+1)*g*J) = 0 := by
    have he : U^(n+1)*g*J = X^(n+1)*(D^(n+1)*g*J) := by dsimp [U]; rw [mul_pow]; ring
    rw [he,coeff_X_pow_mul',if_neg (by omega)]
  rw [hhigh,zero_add]
  have ht : (trunc (n+1) f : PS).subst U =
      ∑ k ∈ range (n+1), C (coeff k f) * U^k := by
    rw [subst_coe hU]
    exact eval₂_trunc_eq_sum_range U C (n+1) f
  rw [ht,Finset.sum_mul,map_sum]
  rw [Finset.sum_eq_single n]
  · rw [mul_assoc,coeff_C_mul]
    have he : coeff n (U^n*J) = 1 := by
      simpa [U,J,mul_assoc] using residue_monomial D hD n 0
    rw [he,mul_one]
  · intro k hk hkn
    have hk' : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [mul_assoc,coeff_C_mul]
    have he : coeff n (U^k*J) = 0 := by
      have hl : n-k ≠ 0 := by omega
      have h := residue_monomial D hD k (n-k)
      simpa [U,J,Nat.add_sub_of_le hk',hl,mul_assoc] using h
    rw [he,mul_zero]
  · intro hn
    exact False.elim (hn (mem_range.mpr (Nat.lt_succ_self n)))

lemma cube_injective_at_one {f g : PS} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (hpow : f^3 = g^3) : f = g := by
  have hprod : (f-g)*(f^2+f*g+g^2) = 0 := by
    calc
      _ = f^3-g^3 := by ring
      _ = 0 := sub_eq_zero.mpr hpow
  have hnonzero : f^2+f*g+g^2 ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [hf,hg] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hnonzero)

lemma binomial_cube (r : ℚ) :
    (PowerSeries.binomialSeries ℚ r)^3 = PowerSeries.binomialSeries ℚ (3*r) := by
  rw [show 3*r = (r+r)+r by ring,binomialSeries_add,binomialSeries_add]
  ring

def cubicD : PS := 3+3*X+X^2

lemma cubic_substitution (n : ℕ) (hn : 1 ≤ n) :
    (PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)).subst (X*cubicD) =
      (1+(X:PS))^(9*n-2) := by
  let U : PS := X*cubicD
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  let f : PS := PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)
  have hf : constantCoeff (f.subst U) = 1 := by
    have h := constantCoeff_subst_eq_zero hU0 (f-1) (by simp [f])
    rw [subst_sub hU] at h
    have hone : (1:PS).subst U = 1 := by
      rw [←coe_substAlgHom hU,map_one]
    have h' : constantCoeff (f.subst U - (1:PS).subst U) = 0 := h
    rw [map_sub,hone,map_one] at h'
    exact sub_eq_zero.mp h'
  change f.subst U = (1+(X:PS))^(9*n-2)
  apply cube_injective_at_one hf (by simp)
  have hnat : 3*(3*(n:ℚ)-2/3) = ((9*n-2:ℕ):ℚ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hc : f^3 = (1+(X:PS))^(9*n-2) := by
    dsimp [f]
    rw [binomial_cube,hnat,binomialSeries_nat]
  have hbase : 1+U = (1+(X:PS))^3 := by dsimp [U,cubicD]; ring
  calc
    (f.subst U)^3 = (f^3).subst U := (subst_pow hU f 3).symm
    _ = ((1+(X:PS))^(9*n-2)).subst U := by rw [hc]
    _ = (1+U)^(9*n-2) := by
      rw [subst_pow hU,subst_add hU,subst_X hU]
      congr 2
      rw [←coe_substAlgHom hU,map_one]
    _ = ((1+(X:PS))^(9*n-2))^3 := by rw [hbase,←pow_mul,←pow_mul]; congr 1; omega

theorem rational_coefficient (n : ℕ) :
    coeff (2*n) (3*(1+(X:PS))^(9*n)*(cubicD⁻¹)^(2*n+1)) =
      Ring.choose (3*(n:ℚ)-2/3) (2*n) := by
  by_cases hn : n = 0
  · subst n
    norm_num [coeff_zero_eq_constantCoeff,cubicD,Ring.choose_zero_right,map_ofNat]
  have hn1 : 1 ≤ n := by omega
  have hD : constantCoeff cubicD ≠ 0 := by norm_num [cubicD,map_ofNat]
  have h := coefficient_change (PowerSeries.binomialSeries ℚ (3*(n:ℚ)-2/3)) cubicD hD (2*n)
  rw [cubic_substitution n hn1] at h
  have hd3 : (PowerSeries.derivative ℚ) (3:PS) = 0 := ((PowerSeries.derivative ℚ)).map_natCast 3
  have hd : (PowerSeries.derivative ℚ) (X*cubicD) = 3*(1+(X:PS))^2 := by
    simp only [cubicD,Derivation.leibniz,derivative_X,derivative_pow,map_add,
      hd3,smul_eq_mul]
    norm_num
    ring
  rw [hd] at h
  have he : (1+(X:PS))^(9*n-2)*(3*(1+(X:PS))^2) = (3:PS)*(1+(X:PS))^(9*n) := by
    calc
      _ = 3*((1+(X:PS))^(9*n-2)*(1+(X:PS))^2) := by ring
      _ = _ := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
  simpa only [he,binomialSeries_coeff,smul_eq_mul,mul_one] using h

end
end A275452Residue

namespace A275453Rational

open PowerSeries
noncomputable section
abbrev PS := PowerSeries ℚ


lemma positive_coefficient (k : ℕ) :
    coeff k (3*(1+(X:PS))*(A275452Residue.cubicD⁻¹)^(k+1)) =
      Ring.choose (-1/3:ℚ) k := by
  let D := A275452Residue.cubicD
  let U : PS := X*D
  let f : PS := PowerSeries.binomialSeries ℚ (-1/3:ℚ)
  have hD : constantCoeff D ≠ 0 := by norm_num [D,A275452Residue.cubicD,map_ofNat]
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hU : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  have hone : PowerSeries.binomialSeries ℚ (1:ℚ) = 1+(X:PS) := by
    simpa using (binomialSeries_nat (R:=ℚ) (A:=ℚ) 1)
  have hc : f^3*(1+(X:PS)) = 1 := by
    dsimp [f]
    rw [A275452Residue.binomial_cube,show 3*(-1/3:ℚ) = -1 by norm_num,
      ←hone,←binomialSeries_add]
    norm_num
  have hbase : 1+U = (1+(X:PS))^3 := by dsimp [U,D,A275452Residue.cubicD];ring
  have hsub : (f.subst U)^3*(1+U) = 1 := by
    have h := congrArg (substAlgHom hU) hc
    simpa only [map_mul,map_pow,map_add,map_one,substAlgHom_X,coe_substAlgHom] using h
  have hf : constantCoeff (f.subst U) = 1 := by
    have h := constantCoeff_subst_eq_zero hU0 (f-1) (by simp [f])
    rw [subst_sub hU] at h
    have h1 : (1:PS).subst U = 1 := by rw [←coe_substAlgHom hU,map_one]
    have h' : constantCoeff (f.subst U - (1:PS).subst U) = 0 := h
    rw [map_sub,h1,map_one] at h'
    exact sub_eq_zero.mp h'
  have hp : f.subst U*(1+(X:PS)) = 1 := by
    apply A275452Residue.cube_injective_at_one (by simp [hf]) (by simp)
    rw [mul_pow,←hbase,hsub,one_pow]
  have hd3 : (PowerSeries.derivative ℚ) (3:PS) = 0 := ((PowerSeries.derivative ℚ)).map_natCast 3
  have hd : (PowerSeries.derivative ℚ) U = 3*(1+(X:PS))^2 := by
    simp only [U,D,A275452Residue.cubicD,Derivation.leibniz,derivative_X,
      derivative_pow,map_add,hd3,smul_eq_mul]
    norm_num
    ring
  have he : f.subst U * (PowerSeries.derivative ℚ) U = 3*(1+(X:PS)) := by
    rw [hd]
    calc
      _ = 3*(1+(X:PS))*(f.subst U*(1+(X:PS))) := by ring
      _ = _ := by rw [hp,mul_one]
  have h := A275452Residue.coefficient_change f D hD k
  change coeff k (f.subst U*(PowerSeries.derivative ℚ) U*(D⁻¹)^(k+1)) = coeff k f at h
  rw [he] at h
  simpa only [D,f,binomialSeries_coeff,smul_eq_mul,mul_one] using h

def cubicDMinus : PS := 3-3*X+X^2

theorem negative_coefficient (k : ℕ) :
    coeff k (3*(1-(X:PS))*(cubicDMinus⁻¹)^(k+1)) =
      Ring.multichoose (1/3:ℚ) k := by
  let D := A275452Residue.cubicD
  let T := rescale (-1:ℚ)
  have hD : constantCoeff D ≠ 0 := by norm_num [D,A275452Residue.cubicD,map_ofNat]
  have hDm : constantCoeff cubicDMinus ≠ 0 := by norm_num [cubicDMinus,map_ofNat]
  have hTD : T D = cubicDMinus := by
    simp only [T,D,A275452Residue.cubicD,map_add,map_mul,map_pow,map_ofNat,rescale_neg_one_X]
    dsimp [cubicDMinus]
    ring
  have hTI : T (D⁻¹) = cubicDMinus⁻¹ := by
    apply (eq_inv_iff_mul_eq_one hDm).mpr
    rw [←hTD,←map_mul,PowerSeries.inv_mul_cancel D hD,map_one]
  have ht : T (3*(1+(X:PS))*(D⁻¹)^(k+1)) =
      3*(1-(X:PS))*(cubicDMinus⁻¹)^(k+1) := by
    simp only [map_mul,map_pow,map_ofNat,map_add,map_one,hTI]
    simp only [T,rescale_neg_one_X,sub_eq_add_neg]
  have h := coeff_rescale (3*(1+(X:PS))*(D⁻¹)^(k+1)) (-1:ℚ) k
  rw [show rescale (-1:ℚ) (3*(1+(X:PS))*(D⁻¹)^(k+1)) =
      3*(1-(X:PS))*(cubicDMinus⁻¹)^(k+1) from ht] at h
  rw [show coeff k (3*(1+(X:PS))*(D⁻¹)^(k+1)) = Ring.choose (-1/3:ℚ) k
    from positive_coefficient k] at h
  rw [h]
  rw [show (-1/3:ℚ) = -(1/3:ℚ) by norm_num,Ring.choose_neg',Units.smul_def,zsmul_eq_mul,
    Int.cast_negOnePow_natCast,←mul_assoc,←mul_pow]
  norm_num

section PolynomialCertificate
variable {R : Type*} [CommRing R]

theorem coefficient_section_three (f0 f1 f2 : PowerSeries R) (n : ℕ) :
    coeff (3*n) (expand 3 (by decide) f0 + X*expand 3 (by decide) f1 +
      X^2*expand 3 (by decide) f2) = coeff n f0 := by
  rw [map_add,map_add,coeff_expand_mul]
  have h1 : coeff (3*n) (X*expand 3 (by decide) f1) = 0 := by
    rw [show (X:PowerSeries R) = X^1 by simp,coeff_X_pow_mul']
    split_ifs with hn
    · apply coeff_expand_of_not_dvd
      rintro ⟨k,hk⟩
      omega
    · rfl
  have h2 : coeff (3*n) (X^2*expand 3 (by decide) f2) = 0 := by
    rw [coeff_X_pow_mul']
    split_ifs with hn
    · apply coeff_expand_of_not_dvd
      rintro ⟨k,hk⟩
      omega
    · rfl
  rw [h1,h2,add_zero,add_zero]

def d0 (x z : R) : R := 27-81*x+x^2-z
def d1 (x : R) : R := -81+36*x
def d2 (x : R) : R := 108-9*x
def b0 (x : R) : R := 27-63*x
def b1 (x : R) : R := -81+21*x
def b2 (x : R) : R := 99-3*x

def sectionQ (x z : R) : R :=
  (d0 x z)^3+x*(d1 x)^3+x^2*(d2 x)^3-3*x*d0 x z*d1 x*d2 x
def sectionP0 (x z : R) : R :=
  ((d0 x z)^2-x*d1 x*d2 x)*b0 x +
  (x*(d1 x)^2-x*d0 x z*d2 x)*b1 x +
  (x^2*(d2 x)^2-x*d0 x z*d1 x)*b2 x
def sectionP1 (x z : R) : R :=
  (x*(d2 x)^2-d0 x z*d1 x)*b0 x +
  ((d0 x z)^2-x*d1 x*d2 x)*b1 x +
  (x*(d1 x)^2-x*d0 x z*d2 x)*b2 x
def sectionP2 (x z : R) : R :=
  ((d1 x)^2-d0 x z*d2 x)*b0 x +
  (x*(d2 x)^2-d0 x z*d1 x)*b1 x +
  ((d0 x z)^2-x*d1 x*d2 x)*b2 x

theorem section_reconstruction (v z : R) :
    ((3-3*v+v^2)^3-z)*
      (sectionP0 (v^3) z+v*sectionP1 (v^3) z+v^2*sectionP2 (v^3) z) =
    3*(1-v)*(3-3*v+v^2)^2*sectionQ (v^3) z := by
  dsimp [sectionP0,sectionP1,sectionP2,sectionQ,d0,d1,d2,b0,b1,b2]
  ring

theorem section_const : sectionP0 (0:R) 0 = 19683 ∧ sectionQ (0:R) 0 = 19683 := by
  norm_num [sectionP0,sectionQ,d0,d1,d2,b0,b1,b2]

end PolynomialCertificate
end
end A275453Rational

namespace RationalDiagonalBridge

noncomputable section

def geometric {A : Type*} [CommRing A] (U v : A) : PowerSeries A :=
  PowerSeries.mk fun n => U*v^(n+1)

theorem geometric_equation {A : Type*} [CommRing A] (U d v : A) (hd : d*v=1) :
    geometric U v * (PowerSeries.C d - PowerSeries.X) = PowerSeries.C U := by
  apply PowerSeries.ext
  intro n
  rw [mul_sub,map_sub,PowerSeries.coeff_mul_C]
  cases n with
  | zero =>
      simp [geometric,PowerSeries.coeff_zero_mul_X]
      linear_combination U*hd
  | succ n =>
      rw [PowerSeries.coeff_succ_mul_X]
      simp only [geometric,PowerSeries.coeff_mk,PowerSeries.coeff_C,
        Nat.succ_ne_zero,if_false]
      rw [pow_succ]
      linear_combination (U*v^(n+1))*hd

/-- A numerator independent of variable zero divided by A-variable_zero has
the expected geometric coefficients. The inverse v of A is supplied explicitly,
so this bridge works over a power-series coefficient ring without field assumptions. -/
theorem coeff_finSucc_quotient (k n : ℕ)
    (P Q : MvPowerSeries (Fin (k+1)) ℚ)
    (U A v : MvPowerSeries (Fin k) ℚ)
    (hP : MvPowerSeries.finSuccEquiv ℚ k P = PowerSeries.C U)
    (hQ : MvPowerSeries.finSuccEquiv ℚ k Q = PowerSeries.C A-PowerSeries.X)
    (hA : A*v=1) (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0) :
    PowerSeries.coeff n (MvPowerSeries.finSuccEquiv ℚ k (P*Q⁻¹)) = U*v^(n+1) := by
  let e := MvPowerSeries.finSuccEquiv ℚ k
  have hprod : e.symm (geometric U v)*Q=P := by
    apply e.injective
    rw [map_mul,AlgEquiv.apply_symm_apply,hP,hQ]
    exact geometric_equation U A v hA
  have heq : P*Q⁻¹=e.symm (geometric U v) := by
    rw [← hprod,mul_assoc,MvPowerSeries.mul_inv_cancel _ hQ0,mul_one]
  rw [heq,AlgEquiv.apply_symm_apply]
  exact PowerSeries.coeff_mk _ _

end
end RationalDiagonalBridge

namespace A275453SecondQuotient

open MvPowerSeries
noncomputable section

abbrev B := MvPowerSeries (Fin 1) ℚ
abbrev T := MvPowerSeries (Fin 2) ℚ

def numerator : T := 3*(1-X 1)
def denominator : T := 3-3*X 1+(X 1)^2-X 0
def D : PowerSeries ℚ := 3-3*PowerSeries.X+PowerSeries.X^2
def lift : PowerSeries ℚ →ₐ[ℚ] B := PowerSeries.toMvPowerSeries 0

theorem coeff_lift (f : PowerSeries ℚ) (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 n) (lift f) = PowerSeries.coeff n f := by
  change MvPowerSeries.coeff (Finsupp.single 0 n) (f.toMvPowerSeries (0 : Fin 1)) = _
  rw [PowerSeries.toMvPowerSeries_eq_subst,PowerSeries.coeff_subst_single]
  simp

theorem coeffW (n : ℕ) :
    PowerSeries.coeff n ((finSuccEquiv ℚ 1) (numerator*denominator⁻¹)) =
      lift (3*(1-PowerSeries.X)*(D⁻¹)^(n+1)) := by
  let U : B := lift (3*(1-PowerSeries.X))
  let A : B := lift D
  let v : B := lift D⁻¹
  have hX : (finSuccEquiv ℚ 1) (X (1 : Fin 2)) = PowerSeries.C (X (0 : Fin 1)) :=
    finSuccEquiv_X_succ (0 : Fin 1)
  have hP : (finSuccEquiv ℚ 1) numerator = PowerSeries.C U := by
    simp [numerator,U,lift,hX,map_ofNat]
  have hQ : (finSuccEquiv ℚ 1) denominator = PowerSeries.C A-PowerSeries.X := by
    simp [denominator,A,D,lift,hX,finSuccEquiv_X_zero,map_ofNat]
  have hD : PowerSeries.constantCoeff D ≠ 0 := by norm_num [D,map_ofNat]
  have hA : A*v=1 := by
    have hh := congrArg lift (PowerSeries.mul_inv_cancel D hD)
    simpa [A,v,map_mul] using hh
  have hQ0 : constantCoeff denominator ≠ 0 := by norm_num [denominator,map_ofNat]
  have hh := RationalDiagonalBridge.coeff_finSucc_quotient 1 n numerator denominator U A v
    hP hQ hA hQ0
  simpa [U,v,map_mul,map_pow] using hh

theorem bivariate_coefficient (n k : ℕ) :
    MvPowerSeries.coeff ((Finsupp.single (0 : Fin 1) k).cons n)
      (numerator*denominator⁻¹) =
      PowerSeries.coeff k (3*(1-PowerSeries.X)*(D⁻¹)^(n+1)) := by
  rw [← coeff_coeff_finSuccEquiv,coeffW,coeff_lift]

theorem diagonal_univariate (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n)
      (numerator*denominator⁻¹) =
      PowerSeries.coeff n (3*(1-PowerSeries.X)*(D⁻¹)^(n+1)) := by
  have he : (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n) =
      (Finsupp.single (0 : Fin 1) n).cons n := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change n = (Finsupp.single (0 : Fin 1) n) i
      fin_cases i
      simp
  rw [he,bivariate_coefficient]

end
end A275453SecondQuotient

namespace A275453Section

open MvPowerSeries
noncomputable section

abbrev B := MvPowerSeries (Fin 2) ℚ
abbrev I := MvPowerSeries (Fin 1) ℚ
abbrev P := MvPolynomial (Fin 2) ℚ

def index (i j : ℕ) : Fin 2 →₀ ℕ := (Finsupp.single (0:Fin 1) j).cons i
def e := finSuccEquiv ℚ 1
def innerExpand : I →+* I := (MvPowerSeries.expand 3 (by decide)).toRingHom
def expandX : B →+* B :=
  e.symm.toRingHom.comp ((PowerSeries.map innerExpand).comp e.toRingHom)

lemma e_expandX (f : B) : e (expandX f) = PowerSeries.map innerExpand (e f) := by
  simp [expandX,RingHom.comp_apply]

lemma expandX_X0 : expandX (X 0) = (X 0:B) := by
  apply e.injective
  rw [e_expandX]
  simp [e,finSuccEquiv_X_zero]

lemma expandX_X1 : expandX (X 1) = (X 1:B)^3 := by
  apply e.injective
  rw [e_expandX,map_pow]
  have hX : e (X (1:Fin 2)) = PowerSeries.C (X (0:Fin 1)) :=
    finSuccEquiv_X_succ 0
  rw [hX,PowerSeries.map_C]
  change PowerSeries.C (MvPowerSeries.expand 3 (by decide) (X (0:Fin 1))) = _
  rw [MvPowerSeries.expand_X,map_pow]

lemma coefficient_expandX (f : B) (i j : ℕ) :
    coeff (index i (3*j)) (expandX f) = coeff (index i j) f := by
  rw [index,index,←coeff_coeff_finSuccEquiv,←coeff_coeff_finSuccEquiv]
  change coeff (Finsupp.single (0:Fin 1) (3*j))
      (PowerSeries.coeff i (e (expandX f))) = _
  rw [e_expandX,PowerSeries.coeff_map]
  change coeff (Finsupp.single (0:Fin 1) (3*j))
      (MvPowerSeries.expand 3 (by decide) (PowerSeries.coeff i (e f))) = _
  rw [show Finsupp.single (0:Fin 1) (3*j) = 3 • Finsupp.single 0 j by
    simp only [Finsupp.smul_single,smul_eq_mul]]
  exact coeff_expand_smul 3 (by decide) _ _

lemma coefficient_three_inner (f0 f1 f2 : I) (n : ℕ) :
    coeff (Finsupp.single (0:Fin 1) (3*n))
      (innerExpand f0 + X 0*innerExpand f1 + (X 0)^2*innerExpand f2) =
      coeff (Finsupp.single (0:Fin 1) n) f0 := by
  have h0 : coeff (Finsupp.single (0:Fin 1) (3*n)) (innerExpand f0) =
      coeff (Finsupp.single (0:Fin 1) n) f0 := by
    rw [show Finsupp.single (0:Fin 1) (3*n) = 3 • Finsupp.single 0 n by
      simp only [Finsupp.smul_single,smul_eq_mul]]
    exact coeff_expand_smul 3 (by decide) _ _
  have hshift (f : I) (r : ℕ) (hr : r = 1 ∨ r = 2) :
      coeff (Finsupp.single (0:Fin 1) (3*n)) ((X 0)^r*innerExpand f) = 0 := by
    rw [X_pow_eq,coeff_monomial_mul]
    simp only [Finsupp.single_le_single]
    split_ifs with hle
    · rw [one_mul,←Finsupp.single_tsub]
      apply coeff_expand_of_not_dvd 3 (by decide) _ (i:=0)
      simp only [Finsupp.single_eq_same]
      rintro ⟨k,hk⟩
      rcases hr with rfl | rfl <;> omega
    · rfl
  have h1 : coeff (Finsupp.single (0:Fin 1) (3*n)) (X 0*innerExpand f1) = 0 := by
    simpa only [pow_one] using hshift f1 1 (Or.inl rfl)
  rw [map_add,map_add,h0,h1,hshift f2 2 (Or.inr rfl),add_zero,add_zero]

theorem coefficient_reconstruction (F f0 f1 f2 : B)
    (hF : F = expandX f0 + X 1*expandX f1 + (X 1)^2*expandX f2) (n : ℕ) :
    coeff (index n (3*n)) F = coeff (index n n) f0 := by
  rw [hF,index,index,←coeff_coeff_finSuccEquiv,←coeff_coeff_finSuccEquiv]
  change coeff (Finsupp.single (0:Fin 1) (3*n))
    (PowerSeries.coeff n (e (expandX f0+X 1*expandX f1+(X 1)^2*expandX f2))) = _
  have hX : e (X (1:Fin 2)) = PowerSeries.C (X (0:Fin 1)) := finSuccEquiv_X_succ 0
  have he : e (expandX f0+X 1*expandX f1+(X 1)^2*expandX f2) =
      PowerSeries.map innerExpand (e f0) + PowerSeries.C (X (0:Fin 1)) *
        PowerSeries.map innerExpand (e f1) + PowerSeries.C ((X (0:Fin 1))^2) *
        PowerSeries.map innerExpand (e f2) := by
    simp only [map_add,map_mul,map_pow,hX,e_expandX]
  rw [he]
  simp only [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_map]
  exact coefficient_three_inner _ _ _ n

def numerator0 : P := A275453Rational.sectionP0 (MvPolynomial.X 1) (MvPolynomial.X 0)
def numerator1 : P := A275453Rational.sectionP1 (MvPolynomial.X 1) (MvPolynomial.X 0)
def numerator2 : P := A275453Rational.sectionP2 (MvPolynomial.X 1) (MvPolynomial.X 0)
def denominator : P := A275453Rational.sectionQ (MvPolynomial.X 1) (MvPolynomial.X 0)

theorem constants : MvPolynomial.constantCoeff numerator0 = 19683 ∧
    MvPolynomial.constantCoeff denominator = 19683 := by
  norm_num [numerator0,denominator,A275453Rational.sectionP0,A275453Rational.sectionQ,
    A275453Rational.d0,A275453Rational.d1,A275453Rational.d2,
    A275453Rational.b0,A275453Rational.b1,A275453Rational.b2,map_ofNat]

set_option maxHeartbeats 800000 in
lemma map_sections {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x z : R) :
    f (A275453Rational.sectionP0 x z) = A275453Rational.sectionP0 (f x) (f z) ∧
    f (A275453Rational.sectionP1 x z) = A275453Rational.sectionP1 (f x) (f z) ∧
    f (A275453Rational.sectionP2 x z) = A275453Rational.sectionP2 (f x) (f z) ∧
    f (A275453Rational.sectionQ x z) = A275453Rational.sectionQ (f x) (f z) := by
  simp [A275453Rational.sectionP0,A275453Rational.sectionP1,A275453Rational.sectionP2,
    A275453Rational.sectionQ,A275453Rational.d0,A275453Rational.d1,A275453Rational.d2,
    A275453Rational.b0,A275453Rational.b1,A275453Rational.b2,map_ofNat]

set_option maxHeartbeats 800000 in
lemma coe_sections :
    (numerator0:B) = A275453Rational.sectionP0 (X 1) (X 0) ∧
    (numerator1:B) = A275453Rational.sectionP1 (X 1) (X 0) ∧
    (numerator2:B) = A275453Rational.sectionP2 (X 1) (X 0) ∧
    (denominator:B) = A275453Rational.sectionQ (X 1) (X 0) := by
  let f : P →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
  have hx1 : f (MvPolynomial.X 1) = X 1 := MvPolynomial.coe_X 1
  have hx0 : f (MvPolynomial.X 0) = X 0 := MvPolynomial.coe_X 0
  have h := map_sections f (MvPolynomial.X 1) (MvPolynomial.X 0)
  rw [hx1,hx0] at h
  exact h

lemma expanded_sections :
    expandX (numerator0:B) = A275453Rational.sectionP0 ((X 1)^3) (X 0) ∧
    expandX (numerator1:B) = A275453Rational.sectionP1 ((X 1)^3) (X 0) ∧
    expandX (numerator2:B) = A275453Rational.sectionP2 ((X 1)^3) (X 0) ∧
    expandX (denominator:B) = A275453Rational.sectionQ ((X 1)^3) (X 0) := by
  rw [coe_sections.1,coe_sections.2.1,coe_sections.2.2.1,coe_sections.2.2.2]
  simpa only [expandX_X0,expandX_X1] using map_sections expandX (X 1) (X 0)

lemma constantCoeff_expandX (f : B) : constantCoeff (expandX f) = constantCoeff f := by
  have h := coefficient_expandX f 0 0
  simpa [index,coeff_zero_eq_constantCoeff] using h

def rawNumerator : B := 3*(1-X 1)*(3-3*X 1+(X 1)^2)^2
def rawDenominator : B := (3-3*X 1+(X 1)^2)^3-X 0
def rawFraction : B := rawNumerator*rawDenominator⁻¹
def fraction0 : B := (numerator0:B)*(denominator:B)⁻¹
def fraction1 : B := (numerator1:B)*(denominator:B)⁻¹
def fraction2 : B := (numerator2:B)*(denominator:B)⁻¹

theorem rational_reconstruction : rawFraction =
    expandX fraction0+X 1*expandX fraction1+(X 1)^2*expandX fraction2 := by
  have hQ0 : constantCoeff (denominator:B) ≠ 0 := by
    change MvPolynomial.constantCoeff denominator ≠ 0
    rw [constants.2]
    norm_num
  have hQne : expandX (denominator:B) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    rw [constantCoeff_expandX,map_zero] at hc
    exact hQ0 hc
  have hfrac (p : P) : expandX ((p:B)*(denominator:B)⁻¹) * expandX (denominator:B) =
      expandX (p:B) := by
    rw [←map_mul,mul_assoc,MvPowerSeries.inv_mul_cancel _ hQ0,mul_one]
  let S : B := expandX fraction0+X 1*expandX fraction1+(X 1)^2*expandX fraction2
  have hS : S*rawDenominator=rawNumerator := by
    apply mul_right_cancel₀ hQne
    calc
      (S*rawDenominator)*expandX (denominator:B) = rawDenominator*
          (expandX (numerator0:B)+X 1*expandX (numerator1:B)+
            (X 1)^2*expandX (numerator2:B)) := by
        dsimp [S,fraction0,fraction1,fraction2]
        linear_combination rawDenominator*hfrac numerator0 +
          (rawDenominator*X 1)*hfrac numerator1 +
          (rawDenominator*(X 1)^2)*hfrac numerator2
      _ = rawNumerator*expandX (denominator:B) := by
        rw [expanded_sections.1,expanded_sections.2.1,expanded_sections.2.2.1,
          expanded_sections.2.2.2]
        exact A275453Rational.section_reconstruction (X 1) (X 0)
  have hRaw0 : constantCoeff rawDenominator ≠ 0 := by
    norm_num [rawDenominator,map_ofNat]
  change rawNumerator*rawDenominator⁻¹ = S
  rw [←hS,mul_assoc,MvPowerSeries.mul_inv_cancel _ hRaw0,mul_one]

theorem first_diagonal_raw (n : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n) fraction0 =
      coeff (index n (3*n)) rawFraction := by
  have he : (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n) = index n n := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change n = (Finsupp.single (0:Fin 1) n) i
      fin_cases i
      simp
  rw [he]
  exact (coefficient_reconstruction _ _ _ _ rational_reconstruction n).symm

def lift : PowerSeries ℚ →ₐ[ℚ] I := PowerSeries.toMvPowerSeries 0

lemma coeff_lift (f : PowerSeries ℚ) (n : ℕ) :
    coeff (Finsupp.single 0 n) (lift f) = PowerSeries.coeff n f := by
  change coeff (Finsupp.single 0 n) (f.toMvPowerSeries (0:Fin 1)) = _
  rw [PowerSeries.toMvPowerSeries_eq_subst,PowerSeries.coeff_subst_single]
  simp

/-- Geometric bridge shared with the second quotient, supplied by verifier_procedure. -/
theorem raw_coeffZ (n : ℕ) : PowerSeries.coeff n (e rawFraction) =
    lift (3*(1-PowerSeries.X)*(A275453Rational.cubicDMinus⁻¹)^(3*n+1)) := by
  let D := A275453Rational.cubicDMinus
  let d : I := lift D
  let v : I := lift D⁻¹
  let U : I := lift (3*(1-PowerSeries.X)*D^2)
  have hX : (finSuccEquiv ℚ 1) (X (1:Fin 2)) = PowerSeries.C (X (0:Fin 1)) :=
    finSuccEquiv_X_succ 0
  have hP : e rawNumerator = PowerSeries.C U := by
    simp [e,rawNumerator,U,D,A275453Rational.cubicDMinus,lift,hX,map_ofNat]
  have hQ : e rawDenominator = PowerSeries.C (d^3)-PowerSeries.X := by
    simp [e,rawDenominator,d,D,A275453Rational.cubicDMinus,lift,hX,map_ofNat,
      finSuccEquiv_X_zero]
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by
    norm_num [D,A275453Rational.cubicDMinus,map_ofNat]
  have hdv : d*v=1 := by
    have h := congrArg lift (PowerSeries.mul_inv_cancel D hD0)
    simpa [d,v,map_mul] using h
  have hA : d^3*v^3=1 := by rw [←mul_pow,hdv,one_pow]
  have hQ0 : constantCoeff rawDenominator ≠ 0 := by norm_num [rawDenominator,map_ofNat]
  have h := RationalDiagonalBridge.coeff_finSucc_quotient 1 n rawNumerator rawDenominator
    U (d^3) (v^3) hP hQ hA hQ0
  change PowerSeries.coeff n (e rawFraction) = U*(v^3)^(n+1) at h
  rw [h]
  have hpow : D^2*(D⁻¹)^2 = 1 := by rw [←mul_pow,PowerSeries.mul_inv_cancel D hD0,one_pow]
  have hid : (3*(1-PowerSeries.X)*D^2)*((D⁻¹)^3)^(n+1) =
      3*(1-PowerSeries.X)*(D⁻¹)^(3*n+1) := by
    rw [←pow_mul,show 3*(n+1)=2+(3*n+1) by omega,pow_add]
    calc
      _ = 3*(1-PowerSeries.X)*(D^2*(D⁻¹)^2)*(D⁻¹)^(3*n+1) := by ring
      _ = _ := by rw [hpow,mul_one]
  change lift (3*(1-PowerSeries.X)*D^2)*((lift D⁻¹)^3)^(n+1) = _
  rw [←map_pow,←map_pow,←map_mul,hid]

theorem first_diagonal (n : ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 => n)
      ((numerator0:B)*(denominator:B)⁻¹) = Ring.multichoose (1/3:ℚ) (3*n) := by
  change coeff _ fraction0 = _
  rw [first_diagonal_raw,index,←coeff_coeff_finSuccEquiv]
  change coeff (Finsupp.single (0:Fin 1) (3*n)) (PowerSeries.coeff n (e rawFraction)) = _
  rw [raw_coeffZ,coeff_lift,A275453Rational.negative_coefficient]

end
end A275453Section

namespace ChristolHadamard
open MvPowerSeries Finset Finsupp
noncomputable section

variable {σ τ ν : Type*}

theorem split_unique (e : σ ↪ ν) (f : τ ↪ ν) (hd : ∀ i j, e i ≠ f j)
    {a c : σ →₀ ℕ} {b d : τ →₀ ℕ}
    (h : mapDomain e a + mapDomain f b = mapDomain e c + mapDomain f d) : a=c ∧ b=d := by
  constructor
  · ext i
    have hi : e i ∉ Set.range f := by rintro ⟨j,hj⟩; exact hd i j hj.symm
    have hh := DFunLike.congr_fun h (e i)
    simpa [mapDomain_of_notMem_range _ _ hi,mapDomain_apply e.injective] using hh
  · ext j
    have hj : f j ∉ Set.range e := by rintro ⟨i,hi⟩; exact hd i j hi
    have hh := DFunLike.congr_fun h (f j)
    simpa [mapDomain_of_notMem_range _ _ hj,mapDomain_apply f.injective] using hh

theorem disjoint_coeff (e : σ ↪ ν) (f : τ ↪ ν) (hd : ∀ i j, e i ≠ f j)
    (p : MvPowerSeries σ ℚ) (q : MvPowerSeries τ ℚ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    coeff (mapDomain e a + mapDomain f b) (rename e p * rename f q) =
      coeff a p * coeff b q := by
  classical
  rw [coeff_mul,Finset.sum_eq_single (mapDomain e a,mapDomain f b)]
  · simp only [←embDomain_eq_mapDomain,coeff_embDomain_rename]
  · rintro ⟨u,v⟩ huv hne
    have huv' : u+v=mapDomain e a + mapDomain f b := by simpa using huv
    by_cases hu : u ∈ Set.range (mapDomain e : (σ →₀ ℕ) → ν →₀ ℕ)
    · obtain ⟨c,rfl⟩ := hu
      by_cases hv : v ∈ Set.range (mapDomain f : (τ →₀ ℕ) → ν →₀ ℕ)
      · obtain ⟨d,rfl⟩ := hv
        obtain ⟨rfl,rfl⟩ := split_unique e f hd huv'
        exact (hne rfl).elim
      · simp [coeff_rename_eq_zero f q hv]
    · simp [coeff_rename_eq_zero e p hu]
  · intro hn
    exact (hn (by simp)).elim

def left : Fin 2 ↪ Fin 4 := Fin.castAddEmb 2
def right : Fin 2 ↪ Fin 4 := Fin.natAddEmb 2

theorem separated (i j : Fin 2) : left i ≠ right j := by
  intro h
  have hh := congrArg Fin.val h
  change i.val = 2+j.val at hh
  omega

def diag (k n : ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n

theorem diag_split (n : ℕ) : mapDomain left (diag 2 n) + mapDomain right (diag 2 n) = diag 4 n := by
  ext i
  have h₁ (u : Fin 2) : (mapDomain left (diag 2 n) + mapDomain right (diag 2 n)) (left u) = n := by
    have hi : left u ∉ Set.range right := by rintro ⟨j,h⟩; exact separated u j h.symm
    simp [mapDomain_of_notMem_range _ _ hi,mapDomain_apply left.injective,diag]
  have h₂ (u : Fin 2) : (mapDomain left (diag 2 n) + mapDomain right (diag 2 n)) (right u) = n := by
    have hi : right u ∉ Set.range left := by rintro ⟨j,h⟩; exact separated j u h
    simp [mapDomain_of_notMem_range _ _ hi,mapDomain_apply right.injective,diag]
  fin_cases i
  · exact h₁ 0
  · exact h₁ 1
  · exact h₂ 0
  · exact h₂ 1

theorem hadamard (p q : MvPowerSeries (Fin 2) ℚ) (n : ℕ) :
    coeff (diag 4 n) (rename left p * rename right q) = coeff (diag 2 n) p * coeff (diag 2 n) q := by
  rw [←diag_split,disjoint_coeff left right separated]

abbrev P₂ := MvPolynomial (Fin 2) ℚ
abbrev P₄ := MvPolynomial (Fin 4) ℚ
abbrev B := MvPowerSeries (Fin 2) ℚ
abbrev T := MvPowerSeries (Fin 4) ℚ

def weights (i : Fin 4) : ℚ := if i=0 then 729 else 1
def scalePoly : P₄ →ₐ[ℚ] P₄ :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (weights i) * MvPolynomial.X i)
def combine (p s : P₂) : P₄ := scalePoly (MvPolynomial.rename left p * MvPolynomial.rename right s)

theorem scale_coe (p : P₄) : rescale weights (p : T) = (scalePoly p : T) := by
  rw [rescale_eq_subst,subst_coe]
  induction p using MvPolynomial.induction_on with
  | C a => simp [scalePoly]; rfl
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,MvPolynomial.coe_mul,hp]
    congr 1
    simp [scalePoly]
    exact Algebra.smul_def _ _

theorem scale_const (p : P₄) : MvPolynomial.constantCoeff (scalePoly p) = MvPolynomial.constantCoeff p := by
  change constantCoeff (scalePoly p : T) = constantCoeff (p : T)
  rw [←scale_coe,←coeff_zero_eq_constantCoeff_apply,coeff_rescale]
  simp
  rfl

theorem combine_const (q v : P₂) : MvPolynomial.constantCoeff (combine q v) =
    MvPolynomial.constantCoeff q * MvPolynomial.constantCoeff v := by
  simp [combine,scale_const,MvPolynomial.constantCoeff_rename]

theorem combine_coe (p u : P₂) : (combine p u : T) =
    rescale weights (rename left (p:B) * rename right (u:B)) := by
  rw [combine,←scale_coe]
  simp [rename_coe]

theorem scale_diag (p : T) (n : ℕ) :
    coeff (diag 4 n) (rescale weights p) = 729^n * coeff (diag 4 n) p := by
  rw [coeff_rescale,Finsupp.prod_fintype _ _ (by simp)]
  simp [diag,weights]

theorem combine_diag (p q u v : P₂)
    (hq : MvPolynomial.constantCoeff q ≠ 0) (hv : MvPolynomial.constantCoeff v ≠ 0) (n : ℕ) :
    coeff (diag 4 n) ((combine p u : T) * (combine q v : T)⁻¹) =
    729^n * (coeff (diag 2 n) ((p:B)*(q:B)⁻¹) * coeff (diag 2 n) ((u:B)*(v:B)⁻¹)) := by
  let F : T := rename left ((p:B)*(q:B)⁻¹) * rename right ((u:B)*(v:B)⁻¹)
  have h₁ : ((p:B)*(q:B)⁻¹)*(q:B) = p := by rw [mul_assoc,MvPowerSeries.inv_mul_cancel (q:B) hq,mul_one]
  have h₂ : ((u:B)*(v:B)⁻¹)*(v:B) = u := by rw [mul_assoc,MvPowerSeries.inv_mul_cancel (v:B) hv,mul_one]
  have hF : rescale weights F * (combine q v : T) = (combine p u : T) := by
    rw [combine_coe,combine_coe,←map_mul]
    congr 1
    change (_ * _) * (_ * _) = _
    rw [mul_mul_mul_comm,←map_mul,←map_mul,h₁,h₂]
  have hD : constantCoeff (combine q v : T) ≠ 0 := by
    change MvPolynomial.constantCoeff (combine q v) ≠ 0
    rw [combine_const]
    exact mul_ne_zero hq hv
  rw [←hF,mul_assoc,MvPowerSeries.mul_inv_cancel _ hD,mul_one,scale_diag]
  rw [show coeff (diag 4 n) F = _ from hadamard _ _ n]

end
end ChristolHadamard

namespace Christol453Coefficients
noncomputable section

def poch (x : ℚ) (n : ℕ) := (ascPochhammer ℚ n).eval x

theorem poch_succ (x : ℚ) (n : ℕ) : poch x (n+1) = poch x n * (x+n) :=
  ascPochhammer_succ_eval n x

theorem poch_pos {x : ℚ} (hx : 0 < x) (n : ℕ) : 0 < poch x n := by
  induction n with
  | zero => norm_num [poch]
  | succ n ih => rw [poch_succ]; positivity

theorem triplication (n : ℕ) :
    poch (1/3) (3*n) = 27^n*poch (1/9) n*poch (4/9) n*poch (7/9) n := by
  induction n with
  | zero => norm_num [poch]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega,poch_succ,poch_succ,poch_succ,ih,pow_succ]
    rw [poch_succ,poch_succ,poch_succ]
    push_cast
    ring

theorem factorial_triplication (n : ℕ) :
    ((3*n).factorial : ℚ) = 27^n*poch (1/3) n*poch (2/3) n*(n.factorial:ℚ) := by
  induction n with
  | zero => norm_num [poch]
  | succ n ih =>
    rw [show 3*(n+1)=3*n+1+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ,
      Nat.factorial_succ,Nat.factorial_succ n,poch_succ,poch_succ,pow_succ]
    push_cast
    rw [ih]
    ring

theorem multichoose_eq (k : ℕ) : Ring.multichoose (1/3:ℚ) k =
    poch (1/3) k / (k.factorial:ℚ) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1/3:ℚ) k
  rw [Polynomial.ascPochhammer_smeval_eq_eval,nsmul_eq_mul] at h
  exact h

theorem product_identity (n : ℕ) :
    729^n * (Ring.multichoose (1/3:ℚ) (3*n) * Ring.multichoose (1/3:ℚ) n) =
      OMA.S_oeis_a275453.a n := by
  change _ = 729^n*poch (1/9) n*poch (4/9) n*poch (7/9) n /
    (poch (2/3) n*(n.factorial:ℚ)^2)
  rw [multichoose_eq,multichoose_eq,triplication,factorial_triplication]
  have h₁ := (poch_pos (show (0:ℚ)<1/3 by norm_num) n).ne'
  have h₂ := (poch_pos (show (0:ℚ)<2/3 by norm_num) n).ne'
  have h₃ : (n.factorial:ℚ) ≠ 0 := by positivity
  have h₄ : (27:ℚ)^n ≠ 0 := by positivity
  field_simp

end
end Christol453Coefficients

namespace Christol453Witness
open ChristolHadamard
noncomputable section

def smallP : P₂ := 3*(1-MvPolynomial.X 1)
def smallQ : P₂ := 3-3*MvPolynomial.X 1+(MvPolynomial.X 1)^2-MvPolynomial.X 0

theorem small_constant : MvPolynomial.constantCoeff smallQ ≠ 0 := by
  norm_num [smallQ,map_ofNat]

theorem small_diagonal (n : ℕ) :
    MvPowerSeries.coeff (diag 2 n) ((smallP:B)*(smallQ:B)⁻¹) = Ring.multichoose (1/3:ℚ) n := by
  have hp : (smallP:B) = A275453SecondQuotient.numerator := by
    let f : P₂ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
    change f (3*(1-MvPolynomial.X 1)) = _
    rw [map_mul,map_ofNat,map_sub,map_one]
    change 3*(1-((MvPolynomial.X 1 : P₂):B)) = _
    simp only [MvPolynomial.coe_X,A275453SecondQuotient.numerator]
  have hq : (smallQ:B) = A275453SecondQuotient.denominator := by
    let f : P₂ →+* B := MvPolynomial.coeToMvPowerSeries.ringHom
    change f (3-3*MvPolynomial.X 1+(MvPolynomial.X 1)^2-MvPolynomial.X 0) = _
    rw [map_sub,map_add,map_sub,map_mul,map_ofNat,map_pow]
    change 3-3*((MvPolynomial.X 1 : P₂):B)+((MvPolynomial.X 1 : P₂):B)^2-((MvPolynomial.X 0 : P₂):B) = _
    simp only [MvPolynomial.coe_X,A275453SecondQuotient.denominator]
  rw [hp,hq,diag,A275453SecondQuotient.diagonal_univariate]
  exact A275453Rational.negative_coefficient n

end
end Christol453Witness

open ChristolHadamard Christol453Witness in
theorem OMA.solution : type_of% @OMA.S_oeis_a275453.main := by
  let p := A275453Section.numerator0
  let q := A275453Section.denominator
  have hq : MvPolynomial.constantCoeff q ≠ 0 := by
    rw [show MvPolynomial.constantCoeff q = 19683 from A275453Section.constants.2]
    norm_num
  refine ⟨4,combine p smallP,combine q smallQ,?_,?_⟩
  · rw [combine_const]
    exact mul_ne_zero hq small_constant
  · intro n
    change MvPowerSeries.coeff (diag 4 n) _ = _
    rw [combine_diag p q smallP smallQ hq small_constant,small_diagonal]
    have h : MvPowerSeries.coeff (diag 2 n) ((p:B)*(q:B)⁻¹) =
        Ring.multichoose (1/3:ℚ) (3*n) := A275453Section.first_diagonal n
    rw [h,Christol453Coefficients.product_identity]
