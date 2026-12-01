import OMAStatements.S_mo_39514
import Mathlib
open OMA.S_mo_39514
private theorem splitA {n} (A : Mat n) : D A - (E A + F A) = A := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [D,E,F,Matrix.diagonal_apply, h, ne_of_lt h, not_lt_of_ge h.le]
  · subst j; simp [D,E,F]
  · simp [D,E,F,Matrix.diagonal_apply, h, ne_of_gt h, not_lt_of_ge h.le]
private theorem spec {n} (A : Mat n) (hd : ∀ i, A i i ≠ 0) (t w u : ℂ) (hw : w ≠ 0) (hu : w*u = t-1+w) :
    t ∈ spectrum ℂ (L A w) ↔ (u • D A - (t • E A + F A)).det = 0 := by
  let M := D A - w • E A
  have hm : IsUnit M.det := by
    rw [Matrix.det_of_lowerTriangular M (by intro i j hij; change i < j at hij; simp [M,D,E,Matrix.diagonal_apply, ne_of_lt hij, not_lt_of_ge hij.le])]
    simp [M,D,E,Finset.prod_ne_zero_iff,hd]
  have eqn : M * (algebraMap ℂ (Mat n) t - L A w) = w • (u • D A - (t • E A + F A)) := by
    rw [mul_sub, show M * L A w = (1-w) • D A + w • F A by unfold L; change M * (M⁻¹ * _) = _; rw [← mul_assoc, Matrix.mul_nonsing_inv M hm, one_mul]]
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one]
    ext i j
    simp [M, smul_eq_mul] at *
    linear_combination -(D A i j) * hu
  have hh := congrArg Matrix.det eqn
  rw [Matrix.det_mul, Matrix.det_smul] at hh
  change ¬ IsUnit (algebraMap ℂ (Mat n) t - L A w) ↔ _
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  constructor
  · intro h; rw [h,mul_zero] at hh; exact (mul_eq_zero.mp hh.symm).resolve_left (pow_ne_zero _ hw)
  · intro h; rw [h,mul_zero] at hh; exact (mul_eq_zero.mp hh).resolve_left hm.ne_zero
private theorem disk (t u : ℂ) (hu : 1-u ≠ 0) : ‖(1-t)/(1-u)-1‖ < 1 ↔ ‖t-u‖ < ‖1-u‖ := by
  rw [show (1-t)/(1-u)-1 = -(t-u)/(1-u) by field_simp; ring, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hu), one_mul]
theorem OMA.solution : type_of% @OMA.S_mo_39514.main := by
  intro n hn A hd
  constructor
  · intro h
    constructor
    · intro ha
      have hs := (spec A hd 1 1 1 one_ne_zero (by ring)).2 (by simpa [splitA] using ha)
      simpa using h 1 (by simp) 1 hs
    · intro t ht ht1 u hz
      by_contra! bad
      have hu : 1-u ≠ 0 := by intro he; rw [he,norm_zero] at bad; exact (norm_nonneg _).not_gt bad
      let w := (1-t)/(1-u)
      have hw : w ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm ht1)) hu
      have he : w*u = t-1+w := by dsimp [w]; field_simp; ring
      exact (not_lt_of_ge ht) (h w ((disk t u hu).2 bad) t ((spec A hd t w u hw he).2 hz))
  · rintro ⟨ha,h⟩ w hwd t hs
    have hw : w ≠ 0 := by rintro rfl; simpa using hwd
    let u := (t-1+w)/w
    have he : w*u = t-1+w := by dsimp [u]; field_simp
    have hz := (spec A hd t w u hw he).1 hs
    by_contra! ht
    by_cases ht1 : t = 1
    · subst t
      have hu : u = 1 := by simp [u,hw]
      simp only [hu,one_smul,splitA] at hz
      exact ha hz
    · have hu : 1-u ≠ 0 := by intro h'; have : u = 1 := (sub_eq_zero.mp h').symm; rw [this,mul_one] at he; apply ht1; linear_combination -he
      have hw' : (1-t)/(1-u) = w := (div_eq_iff hu).2 (by linear_combination he)
      exact (not_lt_of_ge (h t ht ht1 u hz)) ((disk t u hu).1 (hw' ▸ hwd))
