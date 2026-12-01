import OMAStatements.S_mo_235774
import Mathlib
open OMA.S_mo_235774 MeasureTheory
private def img (p : Plane) : ℝ := p.1^2 + 2*p.2^2
private def tilted (a : ℝ) (p : Plane) := a*p.1+p.2^2
private lemma dneg (i : Fin 2) (f : Plane → ℝ) : partialD i (fun p => -f p) = fun p => -partialD i f p := by
  funext p
  fin_cases i <;> simp [partialD,deriv.fun_neg]
private lemma negH (f : Plane → ℝ) (p : Plane) (i j : Fin 2) : H (fun t => -f t) p i j = -H f p i j := by
  unfold H
  rw [dneg j, dneg i]
private lemma trace_neg (f : Plane → ℝ) : (H (fun t => -f t) 0).trace = -(H f 0).trace := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [negH, negH]
  ring
private lemma tr_img : (H img 0).trace = 6 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  norm_num [H, partialD, img, deriv_add_const, deriv_const_add, deriv_const_mul]
private lemma htilt (a b : ℝ) : H (tilted a) = H (tilted b) := by
  funext p i j
  fin_cases i <;> fin_cases j <;> simp [H,partialD,tilted,deriv_add_const,deriv_const_add,deriv_const_mul]
private lemma st_tilt (w : Plane → ℝ) (a : ℝ) :
    OMA.S_mo_235774.ST w (tilted a) 0 0 0 = a^2 * (∫ q : Plane, w q) := by
  simp only [OMA.S_mo_235774.ST]
  have hd : ∀ q : Plane, partialD 0 (tilted a) ((0 : Plane)-q) = a := by
    intro q
    simp [partialD, tilted,deriv_add_const]
  simp_rw [hd]
  rw [← integral_const_mul]
  congr 1
  funext q
  ring
theorem OMA.solution : type_of% @OMA.S_mo_235774.main := by
  intro w _ hw hn _
  constructor
  · rintro ⟨F,hF⟩
    have smooth : ContDiff ℝ ⊤ img := by unfold img; fun_prop
    have same : OMA.S_mo_235774.ST w (fun t => -img t) = OMA.S_mo_235774.ST w img := by
      funext p i j
      simp [OMA.S_mo_235774.ST,dneg]
    have eq := (hF (fun t => -img t) smooth.neg).symm.trans ((congrArg F same).trans (hF img smooth))
    rw [trace_neg,tr_img] at eq
    norm_num at eq
  · rintro ⟨G,hG⟩
    have sm (a : ℝ) : ContDiff ℝ ⊤ (tilted a) := by unfold tilted; fun_prop
    have same : H (tilted 1) = H (tilted 2) := htilt 1 2
    have eq := (hG _ (sm 1)).symm.trans ((congrArg G same).trans (hG _ (sm 2)))
    have e := congrArg (fun A : Mat => A 0 0) eq
    change OMA.S_mo_235774.ST w (tilted 1) 0 0 0 = OMA.S_mo_235774.ST w (tilted 2) 0 0 0 at e
    rw [st_tilt, st_tilt, hn] at e
    norm_num at e
