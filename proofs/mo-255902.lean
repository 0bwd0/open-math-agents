import OMAStatements.S_mo_255902
import Mathlib

open OMA.S_mo_255902 Matrix

namespace OMA.P_mo_255902

private def E12 {R : Type*} [CommRing R] (x : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, x; 0, 1], by simp [det_fin_two_of]⟩

private def E21 {R : Type*} [CommRing R] (x : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; x, 1], by simp [det_fin_two_of]⟩

private def D {R : Type*} [CommRing R] (u : Rˣ) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![(u : R), 0; 0, (u⁻¹ : Rˣ)], by simp [det_fin_two_of]⟩

private lemma sl_mul_val {R : Type*} [CommRing R] (A B : SpecialLinearGroup (Fin 2) R) :
    (A * B).1 = A.1 * B.1 := rfl

private lemma sl_one_val {R : Type*} [CommRing R] :
    (1 : SpecialLinearGroup (Fin 2) R).1 = 1 := rfl

private lemma E12_inv {R : Type*} [CommRing R] (x : R) : (E12 x)⁻¹ = E12 (-x) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [sl_mul_val, sl_one_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E12, Matrix.mul_apply, Fin.sum_univ_two]

private lemma E21_inv {R : Type*} [CommRing R] (x : R) : (E21 x)⁻¹ = E21 (-x) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [sl_mul_val, sl_one_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E21, Matrix.mul_apply, Fin.sum_univ_two]

private lemma D_inv {R : Type*} [CommRing R] (u : Rˣ) : (D u)⁻¹ = D u⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  rw [sl_mul_val, sl_one_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]

private lemma comm_D_E12 {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    D u * E12 x * (D u)⁻¹ * (E12 x)⁻¹ = E12 (((u : R) ^ 2 - 1) * x) := by
  rw [D_inv, E12_inv]
  apply Subtype.ext
  simp only [sl_mul_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [D, E12, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma comm_D_E21 {R : Type*} [CommRing R] (u : Rˣ) (x : R) :
    D u * E21 x * (D u)⁻¹ * (E21 x)⁻¹ = E21 ((((u⁻¹ : Rˣ) : R) ^ 2 - 1) * x) := by
  rw [D_inv, E21_inv]
  apply Subtype.ext
  simp only [sl_mul_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [D, E21, Matrix.mul_apply, Fin.sum_univ_two]; try ring)

private lemma D_eq_prod_E {R : Type*} [CommRing R] (u : Rˣ) :
    D u = E12 (u : R) * E21 (-((u⁻¹ : Rˣ) : R)) * E12 (u : R) *
      (E12 (-1) * E21 1 * E12 (-1)) := by
  apply Subtype.ext
  simp only [sl_mul_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D, E12, E21, Matrix.mul_apply, Fin.sum_univ_two]

private lemma decomp_of_isUnit_00 {R : Type*} [CommRing R]
    (A : SpecialLinearGroup (Fin 2) R) (u : Rˣ) (hu : (u : R) = A.1 0 0) :
    A = E21 (A.1 1 0 * (u⁻¹ : Rˣ)) * D u * E12 ((u⁻¹ : Rˣ) * A.1 0 1) := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact A.2
  apply Subtype.ext
  simp only [sl_mul_val]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [E21, D, E12, Matrix.mul_apply, Fin.sum_univ_two, hu]
  · simp [E21, D, E12, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [E21, D, E12, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [E21, D, E12, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : (u : R) * A.1 1 1 = 1 + A.1 0 1 * A.1 1 0 := by
      rw [hu]; linear_combination hdet
    have h2 : A.1 1 1 = ((u⁻¹ : Rˣ) : R) * (1 + A.1 0 1 * A.1 1 0) := by
      rw [← h1, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h2]
    ring

private lemma isUnit_or_isUnit_of_det_one {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k)
    (a b c d : ZMod (ℓ ^ k)) (hdet : a * d - b * c = 1) :
    IsUnit a ∨ IsUnit c := by
  have : NeZero (ℓ ^ k) := ⟨pow_ne_zero k hℓ.ne_zero⟩
  by_contra h
  push Not at h
  obtain ⟨ha, hc⟩ := h
  have hdvd : ∀ x : ZMod (ℓ ^ k), ¬ IsUnit x → ℓ ∣ x.val := by
    intro x hx
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
    rw [Nat.coprime_pow_right_iff (by omega : 0 < k), Nat.coprime_comm, hℓ.coprime_iff_not_dvd] at hx
    exact not_not.mp hx
  have ha' : ℓ ∣ a.val := hdvd a ha
  have hc' : ℓ ∣ c.val := hdvd c hc
  let f : ZMod (ℓ ^ k) →+* ZMod ℓ := ZMod.castHom (dvd_pow_self ℓ (by omega)) (ZMod ℓ)
  have hfa : f a = 0 := by
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]
    exact ha'
  have hfc : f c = 0 := by
    rw [← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_eq_zero_iff]
    exact hc'
  have h01 : (0 : ZMod ℓ) = 1 := by
    have := congrArg f hdet
    simp [map_sub, map_mul, hfa, hfc] at this
    exact this
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact zero_ne_one h01

private lemma mem_of_commutators {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ3 : 3 < ℓ) (hk : 1 ≤ k)
    (K : Subgroup (SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ k))))
    (hcomm : ∀ x y : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ k)), x * y * x⁻¹ * y⁻¹ ∈ K) :
    ∀ A : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ k)), A ∈ K := by
  have h2_unit : IsUnit (2 : ZMod (ℓ ^ k)) := by
    have hndvd : ¬ 2 ∣ ℓ ^ k := by
      intro hd
      have h2ℓ : 2 ∣ ℓ := Nat.prime_two.dvd_of_dvd_pow hd
      have : 2 = ℓ := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ).mp h2ℓ
      omega
    exact ZMod.isUnit_prime_of_not_dvd Nat.prime_two hndvd
  have h3_unit : IsUnit (3 : ZMod (ℓ ^ k)) := by
    have hndvd : ¬ 3 ∣ ℓ ^ k := by
      intro hd
      have h3ℓ : 3 ∣ ℓ := Nat.prime_three.dvd_of_dvd_pow hd
      have : 3 = ℓ := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ).mp h3ℓ
      omega
    exact ZMod.isUnit_prime_of_not_dvd Nat.prime_three hndvd
  obtain ⟨u2, hu2⟩ := h2_unit
  obtain ⟨u3, hu3⟩ := h3_unit
  have hE12 : ∀ y : ZMod (ℓ ^ k), E12 y ∈ K := by
    intro y
    have hc := hcomm (D u2) (E12 ((u3⁻¹ : (ZMod (ℓ ^ k))ˣ) * y))
    rw [comm_D_E12] at hc
    have heq : ((u2 : ZMod (ℓ ^ k)) ^ 2 - 1) * (((u3⁻¹ : (ZMod (ℓ ^ k))ˣ) : ZMod (ℓ ^ k)) * y) = y := by
      have hsq : (u2 : ZMod (ℓ ^ k)) ^ 2 - 1 = (u3 : ZMod (ℓ ^ k)) := by
        rw [hu2, hu3]; norm_num
      rw [hsq, ← mul_assoc, Units.mul_inv, one_mul]
    rwa [heq] at hc
  have hE21 : ∀ y : ZMod (ℓ ^ k), E21 y ∈ K := by
    intro y
    have hc := hcomm (D u2⁻¹) (E21 ((u3⁻¹ : (ZMod (ℓ ^ k))ˣ) * y))
    rw [comm_D_E21] at hc
    have heq : (((u2⁻¹⁻¹ : (ZMod (ℓ ^ k))ˣ) : ZMod (ℓ ^ k)) ^ 2 - 1) *
        (((u3⁻¹ : (ZMod (ℓ ^ k))ˣ) : ZMod (ℓ ^ k)) * y) = y := by
      simp only [inv_inv]
      have hsq : (u2 : ZMod (ℓ ^ k)) ^ 2 - 1 = (u3 : ZMod (ℓ ^ k)) := by
        rw [hu2, hu3]; norm_num
      rw [hsq, ← mul_assoc, Units.mul_inv, one_mul]
    rwa [heq] at hc
  have hD : ∀ u : (ZMod (ℓ ^ k))ˣ, D u ∈ K := by
    intro u
    rw [D_eq_prod_E]
    exact K.mul_mem (K.mul_mem (K.mul_mem (hE12 _) (hE21 _)) (hE12 _))
      (K.mul_mem (K.mul_mem (hE12 _) (hE21 _)) (hE12 _))
  have h_of_unit : ∀ A : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ k)),
      IsUnit (A.1 0 0) → A ∈ K := by
    rintro A ⟨u, hu⟩
    rw [decomp_of_isUnit_00 A u hu]
    exact K.mul_mem (K.mul_mem (hE21 _) (hD u)) (hE12 _)
  intro A
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact A.2
  rcases isUnit_or_isUnit_of_det_one hℓ hk (A.1 0 0) (A.1 0 1) (A.1 1 0) (A.1 1 1) hdet with
    ha | ⟨v, hv⟩
  · exact h_of_unit A ha
  · let t : ZMod (ℓ ^ k) := ((v⁻¹ : (ZMod (ℓ ^ k))ˣ) : ZMod (ℓ ^ k)) * (1 - A.1 0 0)
    have hB00 : (E12 t * A).1 0 0 = 1 := by
      rw [sl_mul_val]
      simp [E12, Matrix.mul_apply, Fin.sum_univ_two]
      rw [← hv]
      calc A.1 0 0 + t * (v : ZMod (ℓ ^ k))
          = A.1 0 0 + (((v⁻¹ : (ZMod (ℓ ^ k))ˣ) : ZMod (ℓ ^ k)) * (v : ZMod (ℓ ^ k))) * (1 - A.1 0 0) := by
            dsimp [t]; ring
        _ = A.1 0 0 + 1 * (1 - A.1 0 0) := by rw [Units.inv_mul]
        _ = 1 := by ring
    have hB : E12 t * A ∈ K := h_of_unit (E12 t * A) (by rw [hB00]; exact isUnit_one)
    have hA : A = (E12 t)⁻¹ * (E12 t * A) := by group
    rw [hA]
    exact K.mul_mem (K.inv_mem (hE12 t)) hB

private lemma toGL_redSL (ℓ n : ℕ) (x : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ n))) :
    SpecialLinearGroup.toGL (redSL ℓ n x) = redGL ℓ n (SpecialLinearGroup.toGL x) := by
  ext i j
  rfl

end OMA.P_mo_255902

theorem OMA.solution : type_of% @OMA.S_mo_255902.main := by
  intro ℓ n hℓ hℓ3 hn G hG_red hH_sub
  let K : Subgroup (SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ (n - 1)))) :=
    (G.comap SpecialLinearGroup.toGL).map (redSL ℓ n)
  have hK_comm : ∀ x y : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ (n - 1))),
      x * y * x⁻¹ * y⁻¹ ∈ K := by
    intro x y
    obtain ⟨g, hgG, hg⟩ := hG_red x
    obtain ⟨h, hhG, hh⟩ := hG_red y
    let w : GeneralLinearGroup (Fin 2) (ZMod (ℓ ^ n)) := g * h * g⁻¹ * h⁻¹
    have hwG : w ∈ G :=
      G.mul_mem (G.mul_mem (G.mul_mem hgG hhG) (G.inv_mem hgG)) (G.inv_mem hhG)
    have hw_det : (w : Matrix (Fin 2) (Fin 2) (ZMod (ℓ ^ n))).det = 1 := by
      have hdet : GeneralLinearGroup.det w = 1 := by
        simp [w, map_mul, map_inv]
      have := congrArg Units.val hdet
      simpa [GeneralLinearGroup.val_det_apply] using this
    let z : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ n)) := ⟨w.val, hw_det⟩
    have hz_toGL : SpecialLinearGroup.toGL z = w := by
      ext i j
      rfl
    have hz_mem : z ∈ G.comap SpecialLinearGroup.toGL := by
      simpa [hz_toGL] using hwG
    have hz_red : redSL ℓ n z = x * y * x⁻¹ * y⁻¹ := by
      apply SpecialLinearGroup.toGL_injective
      rw [OMA.P_mo_255902.toGL_redSL, hz_toGL]
      simp [w, map_mul, map_inv, hg, hh]
    exact ⟨z, hz_mem, hz_red⟩
  have hsurj : ∀ y : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ (n - 1))),
      ∃ x : SpecialLinearGroup (Fin 2) (ZMod (ℓ ^ n)),
        SpecialLinearGroup.toGL x ∈ G ∧ redSL ℓ n x = y := by
    intro y
    have hy : y ∈ K := OMA.P_mo_255902.mem_of_commutators hℓ hℓ3 (by omega) K hK_comm y
    obtain ⟨x, hxG, hxy⟩ := hy
    exact ⟨x, hxG, hxy⟩
  refine ⟨hsurj, ?_⟩
  intro x
  obtain ⟨z, hzG, hzx⟩ := hsurj (redSL ℓ n x)
  have hker : redSL ℓ n (z⁻¹ * x) = 1 := by
    simp [map_mul, map_inv, hzx]
  have hzxG : SpecialLinearGroup.toGL (z⁻¹ * x) ∈ G := hH_sub (z⁻¹ * x) hker
  have hx_eq : SpecialLinearGroup.toGL x =
      SpecialLinearGroup.toGL z * SpecialLinearGroup.toGL (z⁻¹ * x) := by
    rw [← map_mul, mul_inv_cancel_left]
  rw [hx_eq]
  exact G.mul_mem hzG hzxG
