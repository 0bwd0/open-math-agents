import OMAStatements.S_mo_476743
import Mathlib

namespace OMA.S_mo_476743

private lemma part1 (T : Tensor) : assemble (evenPart T) (oddPart T) = T := by
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

private lemma part2 (e o : Entries 4) : AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker := by
  rw [LinearMap.mem_ker, funext_iff]
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  unfold AllOrthogonal
  simp only [Fin.sum_univ_two, assemble, sliceMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg star h0
      simp only [star_add, star_mul, star_star, star_zero] at this
      linear_combination this
    · have := congrArg star h1
      simp only [star_add, star_mul, star_star, star_zero] at this
      linear_combination this
    · have := congrArg star h2
      simp only [star_add, star_mul, star_star, star_zero] at this
      linear_combination this
  · rintro ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg star h0
      simp only [star_add, star_mul, star_star, star_zero] at this
      linear_combination this
    · have := congrArg star h1
      simp only [star_add, star_mul, star_star, star_zero] at this
      linear_combination this
    · have := congrArg star h2
      simp only [star_add, star_mul, star_star, star_zero] at this
      linear_combination this

private lemma part3 (e : Entries 4) : 2 ≤ Module.finrank ℝ (sliceMap e).ker := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (sliceMap e)
  have hdom : Module.finrank ℝ (Entries 4) = 8 := by
    simp [Entries, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hcod : Module.finrank ℝ (Entries 3) = 6 := by
    simp [Entries, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  have hle : Module.finrank ℝ (LinearMap.range (sliceMap e)) ≤ Module.finrank ℝ (Entries 3) :=
    Submodule.finrank_le _
  omega

private noncomputable def reducedMap (e : Entries 4) : Entries 3 →ₗ[ℝ] Entries 3 where
  toFun u := ![
    star (e 0) * u 0 + e 1 * star (u 1) + e 2 * star (u 2),
    star (e 0) * u 1 + e 1 * star (u 0) + e 3 * star (u 2),
    star (e 0) * u 2 + e 2 * star (u 0) + e 3 * star (u 1)]
  map_add' := by
    intro u v
    funext i
    fin_cases i <;> simp [mul_add] <;> ring
  map_smul' := by
    intro c u
    funext i
    fin_cases i <;> simp [Complex.real_smul, mul_add, add_mul] <;> ring

private lemma reducedMap_injective (e : Entries 4) (he : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) :
    Function.Injective (reducedMap e) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  by_contra hne
  have hMpos : 0 < max ‖u 0‖ (max ‖u 1‖ ‖u 2‖) := by
    by_contra hle
    push Not at hle
    apply hne
    funext i
    fin_cases i
    · exact norm_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hle) (norm_nonneg _))
    · exact norm_eq_zero.mp (le_antisymm (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle) (norm_nonneg _))
    · exact norm_eq_zero.mp (le_antisymm (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle) (norm_nonneg _))
  set M := max ‖u 0‖ (max ‖u 1‖ ‖u 2‖) with hMdef
  have h0M : ‖u 0‖ ≤ M := le_max_left _ _
  have h1M : ‖u 1‖ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have h2M : ‖u 2‖ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hr0 : star (e 0) * u 0 + e 1 * star (u 1) + e 2 * star (u 2) = 0 := by
    simpa [reducedMap] using congrFun hu 0
  have hr1 : star (e 0) * u 1 + e 1 * star (u 0) + e 3 * star (u 2) = 0 := by
    simpa [reducedMap] using congrFun hu 1
  have hr2 : star (e 0) * u 2 + e 2 * star (u 0) + e 3 * star (u 1) = 0 := by
    simpa [reducedMap] using congrFun hu 2
  have hb0 : ‖e 0‖ * ‖u 0‖ ≤ (‖e 1‖ + ‖e 2‖ + ‖e 3‖) * M := by
    have hEq : star (e 0) * u 0 = -(e 1 * star (u 1) + e 2 * star (u 2)) := eq_neg_of_add_eq_zero_left (by linear_combination hr0)
    have hnorm : ‖e 0‖ * ‖u 0‖ = ‖e 1 * star (u 1) + e 2 * star (u 2)‖ := by
      calc ‖e 0‖ * ‖u 0‖ = ‖star (e 0)‖ * ‖u 0‖ := by rw [norm_star]
        _ = ‖star (e 0) * u 0‖ := (norm_mul _ _).symm
        _ = ‖-(e 1 * star (u 1) + e 2 * star (u 2))‖ := by rw [hEq]
        _ = ‖e 1 * star (u 1) + e 2 * star (u 2)‖ := norm_neg _
    have htri := norm_add_le (e 1 * star (u 1)) (e 2 * star (u 2))
    rw [norm_mul, norm_mul, norm_star, norm_star] at htri
    nlinarith [norm_nonneg (e 1), norm_nonneg (e 2), norm_nonneg (e 3)]
  have hb1 : ‖e 0‖ * ‖u 1‖ ≤ (‖e 1‖ + ‖e 2‖ + ‖e 3‖) * M := by
    have hEq : star (e 0) * u 1 = -(e 1 * star (u 0) + e 3 * star (u 2)) := eq_neg_of_add_eq_zero_left (by linear_combination hr1)
    have hnorm : ‖e 0‖ * ‖u 1‖ = ‖e 1 * star (u 0) + e 3 * star (u 2)‖ := by
      calc ‖e 0‖ * ‖u 1‖ = ‖star (e 0)‖ * ‖u 1‖ := by rw [norm_star]
        _ = ‖star (e 0) * u 1‖ := (norm_mul _ _).symm
        _ = ‖-(e 1 * star (u 0) + e 3 * star (u 2))‖ := by rw [hEq]
        _ = ‖e 1 * star (u 0) + e 3 * star (u 2)‖ := norm_neg _
    have htri := norm_add_le (e 1 * star (u 0)) (e 3 * star (u 2))
    rw [norm_mul, norm_mul, norm_star, norm_star] at htri
    nlinarith [norm_nonneg (e 1), norm_nonneg (e 2), norm_nonneg (e 3)]
  have hb2 : ‖e 0‖ * ‖u 2‖ ≤ (‖e 1‖ + ‖e 2‖ + ‖e 3‖) * M := by
    have hEq : star (e 0) * u 2 = -(e 2 * star (u 0) + e 3 * star (u 1)) := eq_neg_of_add_eq_zero_left (by linear_combination hr2)
    have hnorm : ‖e 0‖ * ‖u 2‖ = ‖e 2 * star (u 0) + e 3 * star (u 1)‖ := by
      calc ‖e 0‖ * ‖u 2‖ = ‖star (e 0)‖ * ‖u 2‖ := by rw [norm_star]
        _ = ‖star (e 0) * u 2‖ := (norm_mul _ _).symm
        _ = ‖-(e 2 * star (u 0) + e 3 * star (u 1))‖ := by rw [hEq]
        _ = ‖e 2 * star (u 0) + e 3 * star (u 1)‖ := norm_neg _
    have htri := norm_add_le (e 2 * star (u 0)) (e 3 * star (u 1))
    rw [norm_mul, norm_mul, norm_star, norm_star] at htri
    nlinarith [norm_nonneg (e 1), norm_nonneg (e 2), norm_nonneg (e 3)]
  have hMle : ‖e 0‖ * M ≤ (‖e 1‖ + ‖e 2‖ + ‖e 3‖) * M := by
    rcases max_choice ‖u 0‖ (max ‖u 1‖ ‖u 2‖) with hM | hM
    · have hEq : M = ‖u 0‖ := hMdef.trans hM
      rw [hEq] at hb0 ⊢; exact hb0
    · rcases max_choice ‖u 1‖ ‖u 2‖ with hM' | hM'
      · have hEq : M = ‖u 1‖ := (hMdef.trans hM).trans hM'
        rw [hEq] at hb1 ⊢; exact hb1
      · have hEq : M = ‖u 2‖ := (hMdef.trans hM).trans hM'
        rw [hEq] at hb2 ⊢; exact hb2
  nlinarith

private lemma part4 (e : Entries 4) (he : ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖) (w : ℂ) :
    ∃! u : Entries 3, AllOrthogonal (assemble e (completeOdd u w)) := by
  have hinj : Function.Injective (reducedMap e) := reducedMap_injective e he
  have hsurj : Function.Surjective (reducedMap e) := LinearMap.injective_iff_surjective.mp hinj
  let rhs : Entries 3 := ![-(star (e 3) * w), -(star (e 2) * w), -(star (e 1) * w)]
  have hiff : ∀ u : Entries 3,
      AllOrthogonal (assemble e (completeOdd u w)) ↔ reducedMap e u = rhs := by
    intro u
    have h0' : completeOdd u w 0 = u 0 := rfl
    have h1' : completeOdd u w 1 = u 1 := rfl
    have h2' : completeOdd u w 2 = u 2 := rfl
    have h3' : completeOdd u w 3 = w := rfl
    rw [part2, LinearMap.mem_ker, funext_iff, funext_iff]
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
      sliceMap, reducedMap, rhs, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.zero_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      h0', h1', h2', h3']
    constructor
    · rintro ⟨h0, h1, h2⟩
      exact ⟨eq_neg_of_add_eq_zero_left h0, eq_neg_of_add_eq_zero_left h1, eq_neg_of_add_eq_zero_left h2⟩
    · rintro ⟨h0, h1, h2⟩
      exact ⟨by rw [h0]; ring, by rw [h1]; ring, by rw [h2]; ring⟩
  obtain ⟨u, hu⟩ := hsurj rhs
  refine ⟨u, (hiff u).mpr hu, fun u' hu' => hinj (((hiff u').mp hu').trans hu.symm)⟩

private lemma main_proof :
    (∀ T : Tensor, assemble (evenPart T) (oddPart T) = T) ∧
    (∀ e o : Entries 4, AllOrthogonal (assemble e o) ↔ o ∈ (sliceMap e).ker) ∧
    (∀ e : Entries 4, 2 ≤ Module.finrank ℝ (sliceMap e).ker) ∧
    (∀ e : Entries 4, ‖e 1‖ + ‖e 2‖ + ‖e 3‖ < ‖e 0‖ →
      ∀ w : ℂ, ∃! u : Entries 3, AllOrthogonal (assemble e (completeOdd u w))) :=
  ⟨part1, part2, part3, part4⟩

end OMA.S_mo_476743

theorem OMA.solution : type_of% @OMA.S_mo_476743.main := OMA.S_mo_476743.main_proof
