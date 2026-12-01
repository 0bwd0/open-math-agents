import OMAStatements.S_mo_457882

namespace OMA.P_mo_457882

private def E12 (R : Type*) [CommRing R] (t : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩

private def E21 (R : Type*) [CommRing R] (t : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩

private lemma E12_add (R : Type*) [CommRing R] (a b : R) :
    E12 R (a + b) = E12 R a * E12 R b := by
  apply Subtype.ext
  change (E12 R (a + b) : Matrix (Fin 2) (Fin 2) R) =
    (E12 R a : Matrix (Fin 2) (Fin 2) R) * (E12 R b : Matrix (Fin 2) (Fin 2) R)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma E21_add (R : Type*) [CommRing R] (a b : R) :
    E21 R (a + b) = E21 R a * E21 R b := by
  apply Subtype.ext
  change (E21 R (a + b) : Matrix (Fin 2) (Fin 2) R) =
    (E21 R a : Matrix (Fin 2) (Fin 2) R) * (E21 R b : Matrix (Fin 2) (Fin 2) R)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E21, Matrix.mul_apply, Fin.sum_univ_two]

private lemma E12_pow (R : Type*) [CommRing R] (t : R) (m : ℕ) :
    (E12 R t) ^ m = E12 R (m * t) := by
  induction m with
  | zero =>
    apply Subtype.ext
    change ((1 : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (E12 R ((0 : ℕ) * t) : Matrix (Fin 2) (Fin 2) R)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E12]
  | succ m ih =>
    rw [pow_succ, ih, ← E12_add]
    congr 1
    push_cast
    ring

private lemma E21_pow (R : Type*) [CommRing R] (t : R) (m : ℕ) :
    (E21 R t) ^ m = E21 R (m * t) := by
  induction m with
  | zero =>
    apply Subtype.ext
    change ((1 : Matrix.SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (E21 R ((0 : ℕ) * t) : Matrix (Fin 2) (Fin 2) R)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E21]
  | succ m ih =>
    rw [pow_succ, ih, ← E21_add]
    congr 1
    push_cast
    ring

private def diagSL (R : Type*) [CommRing R] (u : Rˣ) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![(u : R), 0; 0, (↑u⁻¹ : R)], by simp [Matrix.det_fin_two, u.mul_inv]⟩

private lemma diagSL_eq (R : Type*) [CommRing R] (u : Rˣ) :
    diagSL R u =
      (E12 R ↑u * E21 R (-↑u⁻¹) * E12 R ↑u) * (E12 R (-1) * E21 R 1 * E12 R (-1)) := by
  apply Subtype.ext
  change (diagSL R u : Matrix (Fin 2) (Fin 2) R) =
    ((E12 R ↑u : Matrix (Fin 2) (Fin 2) R) * (E21 R (-↑u⁻¹) : Matrix (Fin 2) (Fin 2) R) *
      (E12 R ↑u : Matrix (Fin 2) (Fin 2) R)) *
    ((E12 R (-1) : Matrix (Fin 2) (Fin 2) R) * (E21 R 1 : Matrix (Fin 2) (Fin 2) R) *
      (E12 R (-1) : Matrix (Fin 2) (Fin 2) R))
  have huv : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
  have hvu : (↑u⁻¹ : R) * (u : R) = 1 := u.inv_mul
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSL, E12, E21, Matrix.mul_apply, Fin.sum_univ_two, huv, hvu]

private lemma sl2_mem_closure_elementary {R : Type*} [CommRing R] [IsLocalRing R]
    (A : Matrix.SpecialLinearGroup (Fin 2) R) :
    A ∈ Subgroup.closure
      ({E12 R t | t : R} ∪ {E21 R t | t : R}) := by
  let S : Set (Matrix.SpecialLinearGroup (Fin 2) R) :=
    {E12 R t | t : R} ∪ {E21 R t | t : R}
  have h12 : ∀ t : R, E12 R t ∈ Subgroup.closure S := fun t =>
    Subgroup.subset_closure (Or.inl ⟨t, rfl⟩)
  have h21 : ∀ t : R, E21 R t ∈ Subgroup.closure S := fun t =>
    Subgroup.subset_closure (Or.inr ⟨t, rfl⟩)
  have hdiag : ∀ u : Rˣ, diagSL R u ∈ Subgroup.closure S := by
    intro u
    rw [diagSL_eq]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (h12 _) (h21 _)) (h12 _))
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (h12 _) (h21 _)) (h12 _))
  have case_unit : ∀ (B : Matrix.SpecialLinearGroup (Fin 2) R),
      IsUnit (B 0 0) → B ∈ Subgroup.closure S := by
    intro B hu
    obtain ⟨u, hu_eq⟩ := hu
    have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
      have h := B.2
      rw [Matrix.det_fin_two] at h
      exact h
    have huv : (u : R) * (↑u⁻¹ : R) = 1 := u.mul_inv
    have hvu : (↑u⁻¹ : R) * (u : R) = 1 := u.inv_mul
    have hB00 : B 0 0 = u := hu_eq.symm
    have h11 : B 1 1 = (1 + B 0 1 * B 1 0) * ↑u⁻¹ := by
      have h' := congrArg (· * (↑u⁻¹ : R)) hdet
      rw [hB00] at h'
      calc B 1 1 = (u : R) * B 1 1 * ↑u⁻¹ := by rw [mul_right_comm, huv, one_mul]
        _ = (1 + B 0 1 * B 1 0) * ↑u⁻¹ := by
          linear_combination h'
    have hB_eq : B = E21 R (B 1 0 * ↑u⁻¹) * diagSL R u * E12 R (↑u⁻¹ * B 0 1) := by
      apply Subtype.ext
      change (B : Matrix (Fin 2) (Fin 2) R) =
        (E21 R (B 1 0 * ↑u⁻¹) : Matrix (Fin 2) (Fin 2) R) *
          (diagSL R u : Matrix (Fin 2) (Fin 2) R) *
          (E12 R (↑u⁻¹ * B 0 1) : Matrix (Fin 2) (Fin 2) R)
      ext i j
      fin_cases i <;> fin_cases j
      · simp [E12, E21, diagSL, Matrix.mul_apply, Fin.sum_univ_two, hB00]
      · simp [E12, E21, diagSL, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
      · simp [E12, E21, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [E12, E21, diagSL, Matrix.mul_apply, Fin.sum_univ_two]
        rw [h11]
        linear_combination -(1 + B 0 1 * B 1 0) * ↑u⁻¹ * (1 - (u : R) * ↑u⁻¹)
    rw [hB_eq]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (h21 _) (hdiag u)) (h12 _)
  by_cases h00 : IsUnit (A 0 0)
  · exact case_unit A h00
  · have hdet : A 0 0 * A 1 1 + (-(A 0 1 * A 1 0)) = 1 := by
      have h := A.2
      rw [Matrix.det_fin_two] at h
      simpa [sub_eq_add_neg] using h
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hdet with h0 | h1
    · exact False.elim (h00 (isUnit_of_mul_isUnit_left h0))
    · have h0110 : IsUnit (A 0 1 * A 1 0) := by
        simpa using h1.neg
      have h10 : IsUnit (A 1 0) := isUnit_of_mul_isUnit_right h0110
      obtain ⟨v, hv_eq⟩ := h10
      let t := (1 - A 0 0) * ↑v⁻¹
      let B := E12 R t * A
      have hB00 : B 0 0 = 1 := by
        change ((E12 R t : Matrix (Fin 2) (Fin 2) R) * (A : Matrix (Fin 2) (Fin 2) R)) 0 0 = 1
        simp [E12, t, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
        have hv : A 1 0 = v := hv_eq.symm
        change A 0 0 + (1 - A 0 0) * (↑v⁻¹ * A 1 0) = 1
        rw [hv, v.inv_mul, mul_one, add_sub_cancel]
      have hB_mem : B ∈ Subgroup.closure S := case_unit B (by rw [hB00]; exact isUnit_one)
      have hA_eq : A = E12 R (-t) * B := by
        have hinv : E12 R (-t) * E12 R t = 1 := by
          rw [← E12_add, neg_add_cancel]
          apply Subtype.ext
          change (E12 R 0 : Matrix (Fin 2) (Fin 2) R) = 1
          ext i j
          fin_cases i <;> fin_cases j <;> simp [E12]
        rw [← mul_assoc, hinv, one_mul]
      rw [hA_eq]
      exact Subgroup.mul_mem _ (h12 (-t)) hB_mem

private lemma isUnit_natCast_padicInt {p m : ℕ} [hp : Fact p.Prime] (hpm : ¬ p ∣ m) :
    IsUnit (m : ℤ_[p]) := by
  have hcop : Nat.Coprime p m := hp.out.coprime_iff_not_dvd.mpr hpm
  have hab := Nat.gcd_eq_gcd_ab p m
  rw [hcop] at hab
  have hadd : (p : ℤ_[p]) * ((p.gcdA m : ℤ) : ℤ_[p]) +
      (m : ℤ_[p]) * ((p.gcdB m : ℤ) : ℤ_[p]) = 1 := by
    exact_mod_cast hab.symm
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hadd with hp_unit | hm_unit
  · exfalso
    have hz : IsUnit (PadicInt.toZMod ((p : ℤ_[p]) * ((p.gcdA m : ℤ) : ℤ_[p]))) :=
      RingHom.isUnit_map PadicInt.toZMod hp_unit
    have hzero : PadicInt.toZMod ((p : ℤ_[p]) * ((p.gcdA m : ℤ) : ℤ_[p])) = 0 := by
      simp [map_mul]
    rw [hzero] at hz
    have : NeZero p := ⟨hp.out.ne_zero⟩
    have : Nontrivial (ZMod p) := ZMod.nontrivial p
    exact not_isUnit_zero hz
  · exact isUnit_of_mul_isUnit_left hm_unit

theorem main : type_of% @OMA.S_mo_457882.main := by
  intro p hp
  have part2 : ∀ N : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p]),
      N.Normal → N.FiniteIndex → ¬ p ∣ N.index → N = ⊤ := by
    intro N hN_norm hN_fin hN_ndvd
    have : N.Normal := hN_norm
    have : N.FiniteIndex := hN_fin
    let π : Matrix.SpecialLinearGroup (Fin 2) ℤ_[p] →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p] :=
      QuotientGroup.mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ_[p]))
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective _
    obtain ⟨u, hu_eq⟩ := isUnit_natCast_padicInt hN_ndvd
    have helem : ∀ t : ℤ_[p],
        π (E12 ℤ_[p] t) ∈ N ∧ π (E21 ℤ_[p] t) ∈ N := by
      intro t
      have h1 : π (E12 ℤ_[p] (↑u⁻¹ * t)) ^ N.index ∈ N := Subgroup.pow_index_mem N _
      have h2 : π (E21 ℤ_[p] (↑u⁻¹ * t)) ^ N.index ∈ N := Subgroup.pow_index_mem N _
      rw [← map_pow, E12_pow, ← hu_eq, ← mul_assoc, u.mul_inv, one_mul] at h1
      rw [← map_pow, E21_pow, ← hu_eq, ← mul_assoc, u.mul_inv, one_mul] at h2
      exact ⟨h1, h2⟩
    have h_sub_le : Subgroup.closure
        ({E12 ℤ_[p] t | t : ℤ_[p]} ∪ {E21 ℤ_[p] t | t : ℤ_[p]}) ≤ N.comap π := by
      rw [Subgroup.closure_le]
      rintro A (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact (helem t).1
      · exact (helem t).2
    rw [eq_top_iff]
    intro g _
    obtain ⟨A, rfl⟩ := hπ_surj g
    exact h_sub_le (sl2_mem_closure_elementary A)
  refine ⟨?_, part2⟩
  rintro ⟨H, _, _, f, hf_surj, hH_ndvd, K, hK_comm, hK_ncyc⟩
  have hker_norm : f.ker.Normal := MonoidHom.normal_ker f
  have hEquiv := QuotientGroup.quotientKerEquivOfSurjective f hf_surj
  have hfin : Finite (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℤ_[p] ⧸ f.ker) :=
    Finite.of_equiv H hEquiv.symm.toEquiv
  have hker_fin : f.ker.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ _ hfin
  have hker_idx : f.ker.index = Nat.card H := by
    rw [Subgroup.index, Nat.card_congr hEquiv.toEquiv]
  rw [← hker_idx] at hH_ndvd
  have hker_top : f.ker = ⊤ := part2 f.ker hker_norm hker_fin hH_ndvd
  have hsub : Subsingleton H := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨gx, rfl⟩ := hf_surj x
    obtain ⟨gy, rfl⟩ := hf_surj y
    have hx1 : f gx = 1 := (MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top gx))
    have hy1 : f gy = 1 := (MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top gy))
    rw [hx1, hy1]
  exact hK_ncyc inferInstance

end OMA.P_mo_457882

theorem OMA.solution : type_of% @OMA.S_mo_457882.main := OMA.P_mo_457882.main
