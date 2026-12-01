import OMAStatements.S_mo_248164

open OMA.S_mo_248164 Polynomial
open scoped BigOperators

namespace OMA.X_mo_248164

/-- The norm of a finite sum with a unique nonzero largest summand norm is that
largest norm. Equal zero summand norms do not affect this argument. -/
theorem norm_sum_eq_largest {F I : Type} [NormedField F] [IsUltrametricDist F]
    [Fintype I] [Nonempty I] (f : I → F)
    (hdistinct : ∀ i j, i ≠ j → ‖f i‖ = ‖f j‖ → ‖f i‖ = 0) :
    ∃ i, ‖∑ j, f j‖ = ‖f i‖ ∧ ∀ j, ‖f j‖ ≤ ‖f i‖ := by
  classical
  obtain ⟨i, _, himax⟩ := Finset.exists_max_image Finset.univ (fun j => ‖f j‖)
    Finset.univ_nonempty
  have hmax (j : I) := himax j (Finset.mem_univ j)
  refine ⟨i, ?_, hmax⟩
  by_cases hi : ‖f i‖ = 0
  · have hz (j : I) : f j = 0 := norm_le_zero_iff.mp (hi ▸ hmax j)
    simp [hz]
  have hipos : 0 < ‖f i‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hi)
  let s := Finset.univ.erase i
  have hrest : ‖∑ j ∈ s, f j‖ < ‖f i‖ := by
    rcases s.eq_empty_or_nonempty with h | h
    · simpa [h] using hipos
    obtain ⟨j, hj, hbound⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h f
    have hji := (Finset.mem_erase.mp hj).1
    exact hbound.trans_lt (lt_of_le_of_ne (hmax j) fun he => hi (he.symm.trans (hdistinct j i hji he)))
  rw [← Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)]
  exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hrest.ne).trans
    (max_eq_right hrest.le)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev F := PadicAlgCl 2
abbrev B := ℚ_[2]

theorem norm_two : ‖(2 : F)‖ = (2 : ℝ)⁻¹ := by
  simpa only [PadicAlgCl.coe_eq, map_ofNat, Nat.cast_ofNat] using (PadicAlgCl.norm_extends 2 (2 : B)).trans (Padic.norm_p (p := 2))

theorem norm_root {π : F} (hπ : π ^ 4 = 2) :
    0 < ‖π‖ ∧ ‖π‖ < 1 ∧ ‖π‖ ^ 4 = (2 : ℝ)⁻¹ := by
  have hnorm : ‖π‖ ^ 4 = (2 : ℝ)⁻¹ := by rw [← norm_pow, hπ, norm_two]
  have hpos : 0 < ‖π‖ := norm_pos_iff.mpr (by rintro rfl; norm_num at hπ)
  refine ⟨hpos, ?_, hnorm⟩
  by_contra! hle
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hle 4
  norm_num [hnorm] at this

theorem residue_digit (π : F) (hπ : π ^ 4 = 2)
    (x : integerRing 2 (IntermediateField.adjoin B {π})) :
    ∃ (a : Fin 2) (y : integerRing 2 (IntermediateField.adjoin B {π})), x = a.val + ⟨π,
        IntermediateField.subset_adjoin B {π} (Set.mem_singleton π), (norm_root hπ).2.1.le⟩ * y := by
  classical
  let K := IntermediateField.adjoin B {π}
  have hπK : π ∈ K := IntermediateField.subset_adjoin B {π} (Set.mem_singleton π)
  let xK : K := ⟨x.val, x.property.1⟩
  have hπint : IsIntegral B π := Algebra.IsIntegral.isIntegral π
  let b := IntermediateField.adjoin.powerBasis hπint
  have hd : b.dim ≤ 4 := by
    have hdeg : ((X : B[X]) ^ 4 - C 2).natDegree = 4 := natDegree_X_pow_sub_C
    have hne : ((X : B[X]) ^ 4 - C 2) ≠ 0 := by
      intro h
      simp [h] at hdeg
    have hdvd := minpoly.dvd B π (p := (X : B[X]) ^ 4 - C 2) (by simp [hπ, map_ofNat])
    change (minpoly B π).natDegree ≤ 4
    simpa only [hdeg] using natDegree_le_of_dvd hdvd hne
  have hdpos : 0 < b.dim := minpoly.natDegree_pos hπint
  let zeroIndex : Fin b.dim := ⟨0, hdpos⟩
  letI : Nonempty (Fin b.dim) := ⟨zeroIndex⟩
  let a := b.basis.repr xK
  let f (i : Fin b.dim) : F := algebraMap B F (a i) * π ^ i.val
  have hxsum : x.val = ∑ i, f i := by
    have he : K.subtype (∑ i, a i • b.basis i) = x.val :=
      congrArg K.subtype (b.basis.sum_repr xK)
    rw [map_sum] at he
    rw [← he]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [b.basis_eq_pow, Algebra.smul_def, map_mul, map_pow]
    rfl
  let q : ℝ := ‖π‖
  obtain ⟨hq, hq₁, hq₄⟩ := norm_root hπ
  change 0 < q at hq
  change q < 1 at hq₁
  change q ^ 4 = (2 : ℝ)⁻¹ at hq₄
  have hvaluation (i : Fin b.dim) (hi : a i ≠ 0) :
      ‖f i‖ = q ^ (4 * (a i).valuation + (i.val : ℤ)) := by
    dsimp only [f]
    rw [norm_mul, norm_algebraMap', norm_pow, Padic.norm_eq_zpow_neg_valuation hi]
    change (2 : ℝ) ^ (-(a i).valuation) * q ^ i.val = _
    rw [zpow_neg, ← inv_zpow, ← hq₄, ← zpow_natCast q 4, ← zpow_mul, ← zpow_natCast q i.val,
      ← zpow_add₀ hq.ne']
    norm_num
  have hdifferent : ∀ i j : Fin b.dim, i ≠ j → ‖f i‖ = ‖f j‖ → ‖f i‖ = 0 := by
    intro i j hij he
    by_contra hnonzero
    have hai : a i ≠ 0 := by rintro hi; exact hnonzero (by simp [f, hi])
    have haj : a j ≠ 0 := by rintro hj; exact hnonzero (he.trans (by simp [f, hj]))
    have he' := (zpow_right_strictAnti₀ hq hq₁).injective
      ((hvaluation i hai).symm.trans (he.trans (hvaluation j haj)))
    apply hij
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  obtain ⟨i, hi, hmax⟩ := norm_sum_eq_largest f hdifferent
  have hbound (j : Fin b.dim) : ‖f j‖ ≤ 1 := calc
    ‖f j‖ ≤ ‖f i‖ := hmax j
    _ = ‖x.val‖ := by rw [hxsum, hi]
    _ ≤ 1 := x.property.2
  have hcoeff (j : Fin b.dim) : ‖a j‖ ≤ 1 := by
    by_cases ha : a j = 0
    · simp [ha]
    have he := (zpow_le_one_iff_right_of_lt_one₀ hq hq₁).mp ((hvaluation j ha) ▸ hbound j)
    have hj := j.isLt
    have hp : 0 ≤ (a j).valuation := by omega
    rw [Padic.norm_eq_zpow_neg_valuation ha]
    change (2 : ℝ) ^ (-(a j).valuation) ≤ 1
    rw [zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 2)]
    omega
  let z : ℤ_[2] := ⟨a zeroIndex, hcoeff zeroIndex⟩
  let digit : Fin 2 := ⟨z.zmodRepr, z.zmodRepr_lt_p⟩
  have hconst : ‖f zeroIndex - (digit.val : F)‖ ≤ q := by
    have hz : ‖a zeroIndex - (digit.val : B)‖ < 1 := z.norm_sub_zmodRepr_lt_one
    have hz' : ‖a zeroIndex - (digit.val : B)‖ ≤ (2 : ℝ)⁻¹ := by
      simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one
        (a zeroIndex - (digit.val : B)) 0).mp (by simpa using hz)
    simp only [f, zeroIndex, pow_zero, mul_one, ← map_natCast (algebraMap B F), ← map_sub,
      norm_algebraMap']
    rw [← hq₄] at hz'
    exact hz'.trans ((pow_le_pow_of_le_one hq.le hq₁.le (by decide : 1 ≤ 4)).trans_eq (pow_one q))
  have hsumrest : ‖∑ j ∈ Finset.univ.erase zeroIndex, f j‖ ≤ q := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hq.le
    intro j hj
    have hneq := (Finset.mem_erase.mp hj).1
    have hjpos : 1 ≤ j.val := by
      by_contra! h
      exact hneq (Fin.ext (by simp [zeroIndex]; omega))
    dsimp only [f]
    rw [norm_mul, norm_algebraMap', norm_pow]
    exact (mul_le_of_le_one_left (by positivity) (hcoeff j)).trans
      ((pow_le_pow_of_le_one hq.le hq₁.le hjpos).trans_eq (pow_one q))
  have hdiff : ‖x.val - (digit.val : F)‖ ≤ q := by
    rw [hxsum, ← Finset.sum_erase_add Finset.univ f (Finset.mem_univ zeroIndex), add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hsumrest hconst)
  have hπne : π ≠ 0 := norm_pos_iff.mp hq
  let y : integerRing 2 K := ⟨(x.val - digit.val) / π,
    K.div_mem (K.sub_mem x.property.1 (K.natCast_mem digit.val)) hπK,
    by rw [norm_div]; exact (div_le_one₀ hq).2 hdiff⟩
  refine ⟨digit, y, Subtype.ext ?_⟩
  change x.val = (digit.val : F) + π * ((x.val - digit.val) / π)
  field_simp
  ring

theorem ghost_reduction {R Q : Type} [CommRing R] [CommRing Q]
    (ρ : R →+* Q) (h2 : (2 : Q) = 0) (a : ℕ → R) (n : ℕ) :
    ρ (ghost 2 a n) = (ρ (a 0)) ^ (2 ^ n) := by
  rw [ghost, map_sum]
  calc
    _ = ρ ((2 : R) ^ 0 * a 0 ^ (2 ^ (n - 0))) := by
      refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h => (h (by simp)).elim)
      simp [map_ofNat, h2, zero_pow hi]
    _ = _ := by simp

/-- A linear expression in ghost coordinates zero, one and two kills all
ordinary Witt ghosts after reduction modulo two. -/
theorem ghost_obstruction {R : Type} [CommRing R] (π : R)
    (hpow : π ^ 4 = 2) (hne : ¬ (2 : R) ∣ π ^ 3)
    (hdigit : ∀ x : R, ∃ (a : Fin 2) (y : R), x = (a.val : R) + π * y) :
    ¬ ∃ (m : ℕ) (c : Fin m → R) (a : Fin m → ℕ → R),
      ∀ n : ℕ, π ^ (2 ^ (n + 1) - 1) = ∑ j, c j * ghost 2 (a j) n := by
  classical
  let I : Ideal R := Ideal.span {2}
  let Q := R ⧸ I
  let ρ : R →+* Q := Ideal.Quotient.mk I
  let t := ρ π
  have h2 : (2 : Q) = 0 := by
    rw [← map_ofNat ρ]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have h4 : t ^ 4 = 0 := by rw [← map_pow, hpow, map_ofNat, h2]
  have h3 : t ^ 3 ≠ 0 := by
    rw [← map_pow]
    change Ideal.Quotient.mk I (π ^ 3) ≠ 0
    intro he
    apply hne
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  haveI : Nontrivial Q := nontrivial_of_ne _ _ h3
  haveI : CharP Q 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 (by simpa using h2)
  let F (x : Q) := t ^ 2 * x + t * x ^ 2 + (t ^ 2 + t) * x ^ 4
  have hadd (x y : Q) : F (x + y) = F x + F y := by
    simp only [F, add_pow_char (p := 2), show (4 : ℕ) = 2 ^ 2 by decide,
      add_pow_char_pow (p := 2)]
    ring
  have hbasis (i : Fin 4) : F (t ^ i.val) = 0 := by
    have ht5 : t ^ 5 = 0 := pow_eq_zero_of_le (by decide) h4
    have ht8 : t ^ 8 = 0 := pow_eq_zero_of_le (by decide) h4
    have ht6 : t ^ 6 = 0 := pow_eq_zero_of_le (by decide) h4
    have ht12 : t ^ 12 = 0 := pow_eq_zero_of_le (by decide) h4
    fin_cases i
    · change F (t ^ 0) = 0
      simp only [F, pow_zero, one_pow, mul_one]
      linear_combination (t ^ 2 + t) * h2
    · change F (t ^ 1) = 0
      simp only [F, pow_one, h4, mul_zero, add_zero]
      linear_combination t ^ 3 * h2
    · change F (t ^ 2) = 0
      simp [F, ← pow_mul, ← pow_add, h4, ht8]
    · change F (t ^ 3) = 0
      simp [F, ← pow_mul, ← pow_add, ht5, ht6, ht12]
  have hvanish (x : R) : F (ρ x) = 0 := by
    obtain ⟨a, y, h⟩ := hdigit x
    obtain ⟨b, z, hy⟩ := hdigit y
    obtain ⟨c, w, hz⟩ := hdigit z
    obtain ⟨d, v, hw⟩ := hdigit w
    have hrepr : ρ x = (a.val : Q) + t * (b.val : Q) +
        t ^ 2 * (c.val : Q) + t ^ 3 * (d.val : Q) := by
      rw [h, hy, hz, hw]
      simp only [map_add, map_natCast, map_mul]
      change (a.val : Q) + t * ((b.val : Q) + t * ((c.val : Q) + t * ((d.val : Q) + t * ρ v))) = _
      linear_combination ρ v * h4
    have hbit (e : Fin 2) (i : Fin 4) : F (t ^ i.val * (e.val : Q)) = 0 := by
      fin_cases e
      · simp [F]
      · simpa using hbasis i
    rw [hrepr, hadd, hadd, hadd]
    have h0 : F (a.val : Q) = 0 := by simpa using hbit a 0
    have h1 : F (t * (b.val : Q)) = 0 := by simpa using hbit b 1
    have h2' : F (t ^ 2 * (c.val : Q)) = 0 := hbit c 2
    have h3' : F (t ^ 3 * (d.val : Q)) = 0 := hbit d 3
    simp only [h0, h1, h2', h3', add_zero]
  rintro ⟨m, c, a, h⟩
  have eqn (n : ℕ) : t ^ (2 ^ (n + 1) - 1) = ∑ j, ρ (c j) * (ρ (a j 0)) ^ (2 ^ n) := by
    simpa only [map_pow, map_sum, map_mul, ghost_reduction ρ h2, t] using congrArg ρ (h n)
  have ht7 : t ^ 7 = 0 := pow_eq_zero_of_le (by decide) h4
  let column (n : ℕ) := ∑ j, ρ (c j) * (ρ (a j 0)) ^ (2 ^ n)
  have e0 : t = column 0 := by simpa [column] using eqn 0
  have e1 : t ^ 3 = column 1 := eqn 1
  have e2 : t ^ 7 = column 2 := eqn 2
  have combine : t ^ 2 * t + t * t ^ 3 + (t ^ 2 + t) * t ^ 7 = 0 := calc
    _ = t ^ 2 * column 0 + t * column 1 + (t ^ 2 + t) * column 2 := by
      linear_combination t ^ 2 * e0 + t * e1 + (t ^ 2 + t) * e2
    _ = 0 := by
      dsimp only [column]
      simp only [Nat.reducePow, pow_one]
      have mul_column (u : Q) (v : Fin m → Q) :
          u * (∑ j, v j) = ∑ j, u * v j := Finset.mul_sum Finset.univ v u
      have add_columns (u v : Fin m → Q) :
          (∑ j, u j) + ∑ j, v j = ∑ j, (u j + v j) := Finset.sum_add_distrib.symm
      rw [mul_column, mul_column, mul_column, add_columns, add_columns]
      apply Finset.sum_eq_zero
      intro j _
      calc
        _ = ρ (c j) * F (ρ (a j 0)) := by dsimp [F]; ring
        _ = 0 := by rw [hvanish, mul_zero]
  apply h3
  have hmul : t * t ^ 3 = 0 := by rw [← pow_succ' t 3]; exact h4
  simpa only [← pow_succ t 2, ht7, hmul, mul_zero, add_zero] using combine

end OMA.X_mo_248164

open OMA.X_mo_248164 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248164.main) := by
  intro h
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : F) (by decide : 0 < 4)
  obtain ⟨hpos, hlt, hnorm⟩ := norm_root hπ
  let K := IntermediateField.adjoin B {π}
  let O := integerRing 2 K
  let P : O := ⟨π, IntermediateField.subset_adjoin B {π} (Set.mem_singleton π), hlt.le⟩
  have hP : P ^ 4 = 2 := Subtype.ext hπ
  have hdigit : ∀ x : O, ∃ (a : Fin 2) (y : O), x = (a.val : O) + P * y := residue_digit π hπ
  have hndvd : ¬ (2 : O) ∣ P ^ 3 := by
    rintro ⟨u, hu⟩
    have hu' : π ^ 3 = (2 : F) * u.val := congrArg Subtype.val hu
    have hle : ‖π‖ ^ 3 ≤ ‖π‖ ^ 4 := by
      rw [← norm_pow, hu', norm_mul, norm_two, ← hnorm]
      exact mul_le_of_le_one_right (by positivity) u.property.2
    exact (not_le_of_gt (pow_lt_pow_right_of_lt_one₀ hpos hlt (by decide : 3 < 4))) hle
  haveI := IntermediateField.adjoin.finiteDimensional (K := B) (Algebra.IsIntegral.isIntegral π)
  exact ghost_obstruction P hP hndvd hdigit (h 2 K P hpos hlt hdigit)
