import OMAStatements.S_mo_376523
import Mathlib

open OMA.S_mo_376523

private lemma classOf_update_mul {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) (a b : Kˣ) :
    classOf (FreeAbelianGroup.of (Function.update v i (a * b))) =
      classOf (FreeAbelianGroup.of (Function.update v i a)) +
      classOf (FreeAbelianGroup.of (Function.update v i b)) := by
  have hmem : FreeAbelianGroup.of (Function.update v i (a * b)) -
      FreeAbelianGroup.of (Function.update v i a) -
      FreeAbelianGroup.of (Function.update v i b) ∈ relations n K :=
    AddSubgroup.subset_closure (Relation.multilinear v i a b)
  have h0 : classOf (FreeAbelianGroup.of (Function.update v i (a * b)) -
      FreeAbelianGroup.of (Function.update v i a) -
      FreeAbelianGroup.of (Function.update v i b)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hmem
  simp only [map_sub] at h0
  exact eq_of_sub_eq_zero (by rw [sub_add_eq_sub_sub, h0])

private lemma classOf_update_one {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) :
    classOf (FreeAbelianGroup.of (Function.update v i 1)) = 0 := by
  have h := classOf_update_mul v i 1 1
  rw [one_mul] at h
  have h' : classOf (FreeAbelianGroup.of (Function.update v i 1)) + 0 =
      classOf (FreeAbelianGroup.of (Function.update v i 1)) +
      classOf (FreeAbelianGroup.of (Function.update v i 1)) := by
    rw [add_zero]; exact h
  exact (add_left_cancel h').symm

private lemma classOf_update_inv {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) (a : Kˣ) :
    classOf (FreeAbelianGroup.of (Function.update v i a)) +
      classOf (FreeAbelianGroup.of (Function.update v i a⁻¹)) = 0 := by
  rw [← classOf_update_mul, mul_inv_cancel, classOf_update_one]

private lemma classOf_update_cube {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) (a : Kˣ) :
    classOf (FreeAbelianGroup.of (Function.update v i (a ^ 3))) =
      classOf (FreeAbelianGroup.of (Function.update v i a)) +
      classOf (FreeAbelianGroup.of (Function.update v i a)) +
      classOf (FreeAbelianGroup.of (Function.update v i a)) := by
  rw [show a ^ 3 = a * a * a by ring, classOf_update_mul, classOf_update_mul]

private lemma neg_one_symbol_eq_zero_complex {n : ℕ} (hn : 2 ≤ n) :
    classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ))) = 0 := by
  let ζ : ℂ := (1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hmul : ζ * (1 - ζ) = 1 := by
    dsimp only [ζ]
    have hcalc : ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) *
        (1 - ((1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I)) =
        (1 / 4 : ℂ) - ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by
      push_cast; ring
    rw [hcalc, hsq3, Complex.I_sq]
    norm_num
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hζ_sq : ζ ^ 2 = ζ - 1 := by linear_combination -hmul
  have hζ_cube : ζ ^ 3 = -1 := by
    calc ζ ^ 3 = ζ * ζ ^ 2 := by ring
      _ = ζ * (ζ - 1) := by rw [hζ_sq]
      _ = -1 := by linear_combination -hmul
  let z : ℂˣ := Units.mk0 ζ hζ_ne
  have hz_inv : (z⁻¹ : ℂˣ) = (1 - ζ : ℂ) := by
    have h : (z : ℂ) * (z⁻¹ : ℂ) = 1 := by exact_mod_cast Units.mul_inv z
    have h1 : ζ * ((z⁻¹ : ℂˣ) : ℂ) = 1 := by simpa [z] using h
    have h2 : ζ * (((z⁻¹ : ℂˣ) : ℂ) - (1 - ζ)) = 0 := by linear_combination h1 - hmul
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hζ_ne)
  have hz_cube : z ^ 3 = (-1 : ℂˣ) := by
    apply Units.ext
    simpa [z] using hζ_cube
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by decide)
  let v0 : Fin n → ℂˣ := fun _ => (-1 : ℂˣ)
  let v1 : Fin n → ℂˣ := Function.update v0 i0 z
  let v2 : Fin n → ℂˣ := Function.update v1 i1 z
  let v2' : Fin n → ℂˣ := Function.update v1 i1 z⁻¹
  have hv2'_zero : classOf (FreeAbelianGroup.of v2') = 0 := by
    refine (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ?_)
    refine Relation.steinberg v2' i0 i1 hi01 ?_
    have h0 : v2' i0 = z := by
      simp [v2', v1, hi01]
    have h1 : v2' i1 = z⁻¹ := by
      simp [v2']
    rw [h0, h1, hz_inv]
    simp [z]
  have hv2_zero : classOf (FreeAbelianGroup.of v2) = 0 := by
    have h := classOf_update_inv v1 i1 z
    change classOf (FreeAbelianGroup.of v2) + classOf (FreeAbelianGroup.of v2') = 0 at h
    rw [hv2'_zero, add_zero] at h
    exact h
  have hv1_eq : Function.update v1 i1 (z ^ 3) = v1 := by
    rw [hz_cube]
    ext i
    by_cases hi : i = i1
    · subst hi; simp [v1, v0, hi01.symm]
    · simp [hi]
  have hv1_zero : classOf (FreeAbelianGroup.of v1) = 0 := by
    rw [← hv1_eq, classOf_update_cube]
    change classOf (FreeAbelianGroup.of v2) + classOf (FreeAbelianGroup.of v2) +
      classOf (FreeAbelianGroup.of v2) = 0
    simp [hv2_zero]
  have hv0_eq : Function.update v0 i0 (z ^ 3) = v0 := by
    rw [hz_cube]
    ext i
    by_cases hi : i = i0
    · subst hi; simp [v0]
    · simp [hi]
  rw [← hv0_eq, classOf_update_cube]
  change classOf (FreeAbelianGroup.of v1) + classOf (FreeAbelianGroup.of v1) +
    classOf (FreeAbelianGroup.of v1) = 0
  simp [hv1_zero]

private lemma neg_one_symbol_ne_zero_real {n : ℕ} :
    classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) ≠ 0 := by
  classical
  let s : (Fin n → ℝˣ) → ZMod 2 := fun v => if ∀ i : Fin n, (v i : ℝ) < 0 then 1 else 0
  let S : Words n ℝ →+ ZMod 2 := FreeAbelianGroup.lift s
  have hker : relations n ℝ ≤ S.ker := by
    rw [relations, AddSubgroup.closure_le]
    intro w hw
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    cases hw with
    | multilinear v i a b =>
      simp only [map_sub, S, FreeAbelianGroup.lift.of]
      by_cases hall : ∀ j : Fin n, j ≠ i → (v j : ℝ) < 0
      · have hcond : ∀ u : ℝˣ,
            (∀ j : Fin n, ((Function.update v i u j : ℝˣ) : ℝ) < 0) ↔ (u : ℝ) < 0 := by
          intro u
          constructor
          · intro h; simpa using h i
          · intro hu j
            by_cases hj : j = i
            · subst hj; simpa using hu
            · simpa [hj] using hall j hj
        have hmul_neg : ((a * b : ℝˣ) : ℝ) < 0 ↔ ((a : ℝ) < 0 ↔ ¬ (b : ℝ) < 0) := by
          simp only [Units.val_mul]
          have ha : (a : ℝ) ≠ 0 := a.ne_zero
          have hb : (b : ℝ) ≠ 0 := b.ne_zero
          rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
          · constructor
            · intro h; exfalso; linarith [mul_pos_of_neg_of_neg ha' hb']
            · intro h; exfalso; exact (h.mp ha') hb'
          · simp [ha', hb', mul_neg_of_neg_of_pos ha' hb', not_lt.mpr hb'.le]
          · simp [ha', hb', mul_neg_of_pos_of_neg ha' hb', not_lt.mpr ha'.le]
          · constructor
            · intro h; exfalso; linarith [mul_pos ha' hb']
            · intro h; exfalso; exact (not_lt.mpr ha'.le) (h.mpr (not_lt.mpr hb'.le))
        simp only [s, hcond, hmul_neg]
        by_cases ha : (a : ℝ) < 0 <;> by_cases hb : (b : ℝ) < 0 <;> simp [ha, hb] <;> decide
      · push Not at hall
        obtain ⟨j, hji, hj⟩ := hall
        have hnone : ∀ u : ℝˣ, ¬ ∀ k : Fin n, ((Function.update v i u k : ℝˣ) : ℝ) < 0 := by
          intro u h
          have := h j
          simp only [Function.update_of_ne hji] at this
          linarith
        simp [s, hnone]
    | steinberg v i j hij hs =>
      simp only [S, FreeAbelianGroup.lift.of, s]
      have hnot : ¬ ∀ k : Fin n, (v k : ℝ) < 0 := by
        intro h
        linarith [h i, h j]
      simp [hnot]
  intro hzero
  have hmem : FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ)) ∈ relations n ℝ :=
    (QuotientAddGroup.eq_zero_iff _).mp hzero
  have hs0 : S (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) = 0 := hker hmem
  have hs1 : S (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) = 1 := by
    simp only [S, FreeAbelianGroup.lift.of, s]
    rw [if_pos (fun _ => by norm_num)]
  rw [hs1] at hs0
  exact one_ne_zero hs0

private lemma not_represents_all {n : ℕ} (hn : 2 ≤ n)
    (A : Type*) [CommRing A] [Algebra ℝ A] (hrep : Represents n ℝ A) : False := by
  obtain ⟨e, hnat⟩ := hrep
  let x : Words n ℝ := FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))
  let f : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  have hnx := hnat ℝ ℂ f x
  have hn0 := hnat ℝ ℂ f 0
  have hmap_x : FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) x =
      FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ)) := by
    simp only [x, FreeAbelianGroup.map_of]
    congr 1
    ext i
    simp
  rw [hmap_x, neg_one_symbol_eq_zero_complex hn] at hnx
  simp only [map_zero] at hn0
  have hcomp_eq : f.comp (e ℝ (classOf x)) = f.comp (e ℝ 0) := by
    rw [← hnx, ← hn0]
  have hf_inj : Function.Injective f := Complex.ofReal_injective
  have he_eq : e ℝ (classOf x) = e ℝ 0 := by
    ext a
    exact hf_inj (AlgHom.congr_fun hcomp_eq a)
  exact neg_one_symbol_ne_zero_real ((e ℝ).injective he_eq)

theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn hall
  obtain ⟨A, _, _, hrep⟩ := hall ℝ
  exact not_represents_all hn A hrep
