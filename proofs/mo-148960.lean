import OMAStatements.S_mo_148960
import Mathlib

open OMA.S_mo_148960
open scoped TensorProduct

private noncomputable def p2 : Polynomial ℚ := Polynomial.X ^ 2 - 2

private lemma p2_ne_zero : p2 ≠ 0 := by
  intro h
  have := congrArg (fun f : Polynomial ℚ => f.coeff 2) h
  simp [p2] at this

private lemma p2_natDegree : p2.natDegree = 2 := by
  unfold p2
  compute_degree!

private lemma p2_irreducible : Irreducible p2 := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [p2_natDegree]
    decide
  · intro x hx
    simp only [Polynomial.IsRoot, p2, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, sub_eq_zero] at hx
    have hnum : (x.num : ℚ) ^ 2 = 2 * (x.den : ℚ) ^ 2 := by
      have hx' := hx
      rw [← Rat.num_div_den x] at hx'
      have hden : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      field_simp [hden] at hx'
      linarith
    have hnat : x.num.natAbs ^ 2 = 2 * x.den ^ 2 := by
      have hz : (x.num : ℤ) ^ 2 = 2 * (x.den : ℤ) ^ 2 := by exact_mod_cast hnum
      zify
      simpa [sq_abs] using hz
    have hcop : Nat.Coprime x.num.natAbs x.den := x.reduced
    have h2 : 2 ∣ x.num.natAbs ^ 2 := ⟨x.den ^ 2, hnat⟩
    have h2a : 2 ∣ x.num.natAbs := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    obtain ⟨k, hk⟩ := h2a
    have h2b : 2 ∣ x.den ^ 2 := by
      refine ⟨k ^ 2, ?_⟩
      nlinarith
    have h2b' : 2 ∣ x.den := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2b
    have hgcd := Nat.dvd_gcd ⟨k, hk⟩ h2b'
    rw [hcop.gcd_eq_one] at hgcd
    omega

private lemma bℂ_repr_conjV {V : Type} [AddCommGroup V] [Module ℚ V] {ι : Type*}
    (b : Module.Basis ι ℚ V) (x : ℂ ⊗[ℚ] V) (i : ι) :
    (b.baseChange ℂ).repr (conjV V x) i = star ((b.baseChange ℂ).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul z v =>
    simp only [conjV, LinearMap.rTensor_tmul, LinearMap.coe_restrictScalars,
      AlgEquiv.toLinearMap_apply, Complex.conjAe_coe, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def, map_mul, eq_ratCast, Complex.star_def, map_ratCast]
  | add x y hx hy =>
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, hx, hy, star_add]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148960.main) := by
  intro hmain
  have : Fact (Irreducible p2) := ⟨p2_irreducible⟩
  let F := AdjoinRoot p2
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
  let pb : PowerBasis ℚ F := AdjoinRoot.powerBasis p2_ne_zero
  have : FiniteDimensional ℚ F := Module.Finite.of_basis pb.basis
  have : NumberField F := ⟨⟩
  let b : Module.Basis (Fin (Module.finrank ℚ F)) ℚ F := Module.finBasis ℚ F
  let Q : LinearMap.BilinForm ℚ F :=
    ∑ i : Fin (Module.finrank ℚ F), (b.coord i).smulRight (b.coord i)
  let H : PureHodgeStructure F :=
    { weight := 0
      piece := fun p q => if p = 0 ∧ q = 0 then ⊤ else ⊥
      zero_of_ne := fun p q hpq => by
        split_ifs with h
        · exfalso; apply hpq; omega
        · rfl
      iSup_eq_top := by
        refine top_le_iff.mp ?_
        refine le_iSup_of_le 0 ?_
        simp
      indep := by
        intro p
        rw [disjoint_iff]
        by_cases hp : p = 0
        · subst hp
          simp
        · simp [hp]
      conj_mem := fun p q x hx => by
        split_ifs at hx ⊢ <;> simp_all [and_comm] }
  have hQ_eval : ∀ x y : F, Q x y = ∑ i, b.repr x i * b.repr y i := by
    intro x y
    simp [Q, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hQ_base : ∀ x y : ℂ ⊗[ℚ] F,
      Q.baseChange ℂ x y = ∑ i, (b.baseChange ℂ).repr x i * (b.baseChange ℂ).repr y i := by
    intro x y
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a u =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | tmul c v =>
        simp only [LinearMap.BilinForm.baseChange_tmul, hQ_eval,
          Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_sum, map_mul,
          Finset.sum_mul]
        congr 1
        ext i
        ring
      | add y1 y2 hy1 hy2 =>
        rw [map_add, hy1, hy2]
        simp [mul_add, Finset.sum_add_distrib]
    | add x1 x2 hx1 hx2 =>
      rw [map_add, LinearMap.add_apply, hx1, hx2]
      simp [add_mul, Finset.sum_add_distrib]
  let P : Polarization F H :=
    { form := Q
      symm_or_alt := fun x y => by
        simp only [H, zpow_zero, one_mul, hQ_eval]
        congr 1; ext i; ring
      orth := fun p q p' q' x y hx hy hne => by
        dsimp only [H] at hx hy
        split_ifs at hx hy with h1 h2
        · exfalso; rcases hne with hne | hne <;> omega
        · simp only [Submodule.mem_bot] at hy; simp [hy]
        · simp only [Submodule.mem_bot] at hx; simp [hx]
        · simp only [Submodule.mem_bot] at hx; simp [hx]
      pos_def := fun p q x hx hne => by
        dsimp only [H] at hx
        split_ifs at hx with hpq
        · rcases hpq with ⟨rfl, rfl⟩
          simp only [sub_self, zpow_zero, one_mul, hQ_base, bℂ_repr_conjV]
          have him : (∑ i, (b.baseChange ℂ).repr x i * star ((b.baseChange ℂ).repr x i)).im = 0 := by
            simp [Complex.mul_conj, Complex.normSq_apply]
          refine ⟨?_, him⟩
          have hre : (∑ i, (b.baseChange ℂ).repr x i * star ((b.baseChange ℂ).repr x i)).re =
              ∑ i, Complex.normSq ((b.baseChange ℂ).repr x i) := by
            simp [Complex.mul_conj]
          rw [hre]
          have hex : ∃ i, (b.baseChange ℂ).repr x i ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hne
            apply (b.baseChange ℂ).repr.injective
            ext i
            simp [hall i]
          obtain ⟨i0, hi0⟩ := hex
          refine Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
            ⟨i0, Finset.mem_univ _, Complex.normSq_pos.mpr hi0⟩
        · simp only [Submodule.mem_bot] at hx
          exact (hne hx).elim }
  have hCM : NumberField.IsCMField F :=
    hmain F H P F (Algebra.lmul ℚ F) (fun a p q x hx => by
      dsimp only [H] at hx ⊢
      split_ifs at hx ⊢
      · trivial
      · simp_all) rfl
  let φ : F →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) (Real.sqrt 2 : ℂ) (by
    simp only [p2, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_ofNat]
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [hsq, sub_self])
  have hreal : NumberField.ComplexEmbedding.IsReal φ := by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    refine RingHom.ext fun x => ?_
    change star (φ x) = φ x
    induction x using AdjoinRoot.induction_on with
    | ih g =>
      dsimp only [φ]
      rw [AdjoinRoot.lift_mk, Polynomial.eval₂_eq_sum_range]
      simp only [map_sum, map_mul, map_pow, eq_ratCast, map_ratCast,
        Complex.star_def, Complex.conj_ofReal]
  exact hCM.to_isTotallyComplex.complexEmbedding_not_isReal φ hreal
