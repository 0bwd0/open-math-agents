import OMAStatements.S_mo_402633

open MvPolynomial

namespace Sol402633

/-- The three integers 2, 17 and 34. None is a rational square, but every completion of ℚ
contains a square root of at least one of them. -/
def cz : Fin 3 → ℤ := ![2, 17, 34]

/-- The system: three binary quadrics in disjoint pairs of variables,
`T i = x_{i,0}^2 - c_i x_{i,1}^2`. -/
noncomputable def T : Fin 3 → MvPolynomial (Fin 3 × Fin 2) ℚ :=
  fun i => X (i, 0) ^ 2 - C ((cz i : ℚ)) * X (i, 1) ^ 2

lemma T_hom (i : Fin 3) : (T i).IsHomogeneous 2 :=
  (isHomogeneous_X_pow _ _).sub (isHomogeneous_C_mul_X_pow _ _ _)

lemma aeval_T {K : Type} [Field K] [Algebra ℚ K] (x : Fin 3 × Fin 2 → K) (i : Fin 3) :
    aeval x (T i) = x (i, 0) ^ 2 - ((cz i : ℤ) : K) * x (i, 1) ^ 2 := by
  simp [T]

/-- If one `c_i` has a square root `s` in `K`, put `(s, 1)` in block `i` and zeros elsewhere. -/
lemma solvable_of_sq {K : Type} [Field K] [Algebra ℚ K] (i : Fin 3) (s : K)
    (hs : s ^ 2 = ((cz i : ℤ) : K)) : OMA.S_mo_402633.Solvable T K := by
  classical
  refine ⟨fun v => if v.1 = i then (if v.2 = 0 then s else 1) else 0, ?_, ?_⟩
  · intro h
    have h1 := congrFun h (i, 1)
    simp at h1
  · intro j
    rw [aeval_T]
    by_cases hj : j = i
    · subst hj
      simp [hs]
    · simp [hj]

lemma not_sq_between (n a : ℤ) (ha : 0 ≤ a) (h1 : a ^ 2 < n) (h2 : n < (a + 1) ^ 2) :
    ¬ IsSquare n := by
  rintro ⟨r, hr⟩
  have hr2 : r * r = |r| * |r| := (abs_mul_abs_self r).symm
  rcases le_or_gt |r| a with h | h
  · nlinarith [abs_nonneg r]
  · have h' : a + 1 ≤ |r| := h
    nlinarith [abs_nonneg r]

lemma cz_not_sq (i : Fin 3) : ¬ IsSquare ((cz i : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  fin_cases i
  · exact not_sq_between _ 1 (by norm_num) (by simp [cz]) (by simp [cz])
  · exact not_sq_between _ 4 (by norm_num) (by simp [cz]) (by simp [cz])
  · exact not_sq_between _ 5 (by norm_num) (by simp [cz]) (by simp [cz])

/-- Over ℚ the only common zero is `0`. -/
lemma not_solvable_rat : ¬ OMA.S_mo_402633.Solvable T ℚ := by
  rintro ⟨x, hx0, hx⟩
  apply hx0
  funext v
  obtain ⟨i, j⟩ := v
  have h := hx i
  rw [aeval_T] at h
  have h1 : x (i, 1) = 0 := by
    by_contra hne
    apply cz_not_sq i
    refine ⟨x (i, 0) / x (i, 1), ?_⟩
    field_simp
    linear_combination -h
  have h0 : x (i, 0) = 0 := by
    rw [h1] at h
    simpa using h
  fin_cases j
  · simpa using h0
  · simpa using h1

/-- Hensel's lemma for `X^2 - k` with starting point `m`. -/
lemma hensel_sq {p : ℕ} [Fact p.Prime] (k m : ℤ)
    (h : ‖((m ^ 2 - k : ℤ) : ℤ_[p])‖ < ‖((2 * m : ℤ) : ℤ_[p])‖ ^ 2) :
    ∃ z : ℤ_[p], z ^ 2 = (k : ℤ_[p]) := by
  let F : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C k
  have hF : ∀ a : ℤ_[p], F.aeval a = a ^ 2 - k := by
    intro a
    simp [F]
  have hF' : ∀ a : ℤ_[p], F.derivative.aeval a = 2 * a := by
    intro a
    simp [F]
    left
    exact map_ofNat _ _
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := (m : ℤ_[p])) (by
    rw [hF, hF']
    push_cast at h
    exact h)
  exact ⟨z, by rw [hF] at hz; exact sub_eq_zero.mp hz⟩

/-- The odd-residue form: `p ∣ m^2 - k` and `p ∤ 2m`. -/
lemma hensel_sq_dvd {p : ℕ} [Fact p.Prime] (k m : ℤ) (h1 : (p : ℤ) ∣ m ^ 2 - k)
    (h2 : ¬ (p : ℤ) ∣ 2 * m) : ∃ z : ℤ_[p], z ^ 2 = (k : ℤ_[p]) := by
  apply hensel_sq k m
  have hlt := (PadicInt.norm_int_lt_one_iff_dvd (p := p) _).mpr h1
  have hone : ‖((2 * m : ℤ) : ℤ_[p])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) ?_
    by_contra hc
    exact h2 ((PadicInt.norm_int_lt_one_iff_dvd _).mp (lt_of_not_ge hc))
  rw [hone]
  simpa using hlt

lemma sq_of_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℤ) (hk : ((k : ZMod p)) ≠ 0)
    (hsq : IsSquare ((k : ZMod p))) : ∃ z : ℤ_[p], z ^ 2 = (k : ℤ_[p]) := by
  obtain ⟨r, hr⟩ := hsq
  have hrv : (((r.val : ℕ) : ℤ) : ZMod p) = r := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply hensel_sq_dvd k ((r.val : ℕ) : ℤ)
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hr]
    ring
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    intro h
    rcases mul_eq_zero.mp h with h | h
    · exact Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp2) h
    · apply hk
      rw [hr, h, mul_zero]

lemma padic_of_padicInt {p : ℕ} [Fact p.Prime] {k : ℤ} (h : ∃ z : ℤ_[p], z ^ 2 = (k : ℤ_[p])) :
    ∃ s : ℚ_[p], s ^ 2 = (k : ℚ_[p]) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨(z : ℚ_[p]), ?_⟩
  rw [← PadicInt.coe_pow, hz, PadicInt.coe_intCast]

lemma zmod_ne_zero {p : ℕ} [Fact p.Prime] (k : ℤ) (h : ¬ (p : ℤ) ∣ k) : ((k : ZMod p)) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

/-- Every `ℚ_p` contains a square root of 2, 17 or 34. -/
lemma padic_sq (p : ℕ) [hp : Fact p.Prime] :
    ∃ i : Fin 3, ∃ s : ℚ_[p], s ^ 2 = ((cz i : ℤ) : ℚ_[p]) := by
  have hpp := hp.out
  by_cases h2 : p = 2
  · subst h2
    refine ⟨1, padic_of_padicInt (hensel_sq (cz 1) 1 ?_)⟩
    have e1 : ((1 ^ 2 - cz 1 : ℤ)) = -(2 ^ 4 : ℤ) := by simp [cz]
    have e2 : ((2 * 1 : ℤ) : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
    rw [e1, e2, PadicInt.norm_p]
    have h16 : ‖((-(2 ^ 4 : ℤ) : ℤ) : ℤ_[2])‖ ≤ ((2 : ℕ) : ℝ) ^ (-(4 : ℕ) : ℤ) :=
      PadicInt.norm_int_le_pow_iff_dvd.mpr (by norm_num)
    refine lt_of_le_of_lt h16 ?_
    norm_num
  by_cases h17 : p = 17
  · subst h17
    refine ⟨0, padic_of_padicInt (hensel_sq_dvd (cz 0) 6 ?_ ?_)⟩
    · simp [cz]
    · norm_num
  -- odd p different from 17
  have nd2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have h' : p ∣ 2 := by exact_mod_cast h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h')
  have nd17 : ¬ (p : ℤ) ∣ 17 := by
    intro h
    have h' : p ∣ 17 := by exact_mod_cast h
    exact h17 ((Nat.prime_dvd_prime_iff_eq hpp (by norm_num)).mp h')
  have nd34 : ¬ (p : ℤ) ∣ 34 := by
    intro h
    have h' : p ∣ 2 * 17 := by exact_mod_cast h
    rcases (Nat.Prime.dvd_mul hpp).mp h' with h'' | h''
    · exact nd2 (by exact_mod_cast h'')
    · exact nd17 (by exact_mod_cast h'')
  have z2 := zmod_ne_zero (p := p) 2 nd2
  have z17 := zmod_ne_zero (p := p) 17 nd17
  have z34 := zmod_ne_zero (p := p) 34 nd34
  rcases legendreSym.eq_one_or_neg_one p z2 with l2 | l2
  · exact ⟨0, padic_of_padicInt (sq_of_zmod h2 _ z2 ((legendreSym.eq_one_iff p z2).mp l2))⟩
  rcases legendreSym.eq_one_or_neg_one p z17 with l17 | l17
  · exact ⟨1, padic_of_padicInt (sq_of_zmod h2 _ z17 ((legendreSym.eq_one_iff p z17).mp l17))⟩
  have l34 : legendreSym p 34 = 1 := by
    have := legendreSym.mul p 2 17
    norm_num at this
    rw [this, l2, l17]
    norm_num
  exact ⟨2, padic_of_padicInt (sq_of_zmod h2 _ z34 ((legendreSym.eq_one_iff p z34).mp l34))⟩

lemma real_sq : ∃ s : ℝ, s ^ 2 = ((cz 0 : ℤ) : ℝ) :=
  ⟨Real.sqrt 2, by simp [cz]⟩

end Sol402633

open Sol402633 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402633.main) := by
  intro h
  apply not_solvable_rat
  apply h (Fin 3 × Fin 2) (Fin 3) T T_hom
  · obtain ⟨s, hs⟩ := real_sq
    exact solvable_of_sq 0 s hs
  · intro p hp
    obtain ⟨i, s, hs⟩ := padic_sq p
    exact solvable_of_sq i s hs
