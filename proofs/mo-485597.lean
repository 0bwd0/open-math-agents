import OMAStatements.S_mo_485597
import Mathlib

open OMA.S_mo_485597
namespace C4Witness
abbrev G := Multiplicative (Fin 4)
abbrev A := MonoidAlgebra ℂ G
noncomputable def v (h : Fin 4) : ℂ := if h.val = 0 then 1 else if h.val = 1 then Complex.I else if h.val = 2 then -1 else -Complex.I
noncomputable def e : A := .ofCoeff (Finsupp.equivFunOnFinite.symm (fun j : G => v j.toAdd / 4))
private theorem ec (j : G) : e.coeff j = v j.toAdd / 4 := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j : G => v j.toAdd / 4)) j
private theorem conv {K : Type} [Semiring K] (x y : MonoidAlgebra K G) (j : G) :
    (x*y).coeff j = ∑ h : Fin 4, x.coeff (Multiplicative.ofAdd h) * y.coeff (Multiplicative.ofAdd (-h+j.toAdd)) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  rfl
private theorem shift (h j : Fin 4) : v (-h+j) = v (-h) * v j := by
  fin_cases h <;> fin_cases j <;> norm_num [v, Fin.val_neg, Fin.val_add, Fin.val_ofNat, Complex.I_mul_I]
private theorem line (x : A) : x * e = (∑ h : Fin 4, x.coeff (Multiplicative.ofAdd h) * v (-h)) • e := by
  ext j
  rw [conv]
  change _ = (∑ h : Fin 4, x.coeff (Multiplicative.ofAdd h) * v (-h)) * e.coeff j
  rw [Finset.sum_mul, ec]
  apply Finset.sum_congr rfl
  intro h _
  rw [ec, toAdd_ofAdd, shift]
  ring
private theorem idem : e*e = e := by
  rw [line]
  have h : (∑ h : Fin 4, e.coeff (Multiplicative.ofAdd h) * v (-h)) = 1 := by
    norm_num [Fin.sum_univ_four, ec, v, Fin.neg_def, Fin.val_ofNat, div_mul_eq_mul_div, Complex.I_mul_I]
    repeat' split <;> first | contradiction | norm_num at *
  rw [h, one_smul]
private theorem enz : e ≠ 0 := by
  intro h
  have q := congrArg (fun x : A => x.coeff (Multiplicative.ofAdd 0)) h
  change e.coeff (Multiplicative.ofAdd 0) = 0 at q
  rw [ec, toAdd_ofAdd] at q
  norm_num [v] at q
private theorem prim : Primitive e := by
  refine ⟨idem, enz, ?_⟩
  intro f g hf hg hfg hgf he
  obtain ⟨c,hc⟩ : ∃ c : ℂ, f * e = c • e := ⟨_, line f⟩
  obtain ⟨d,hd⟩ : ∃ d : ℂ, g * e = d • e := ⟨_, line g⟩
  have F : f = c • e := by simpa [he, mul_add, hf, hfg] using hc
  have H : g = d • e := by simpa [he, mul_add, hg, hgf] using hd
  rw [F,H,smul_mul_assoc,mul_smul_comm,idem,smul_smul] at hfg
  rcases smul_eq_zero.mp hfg with hz | hz
  · rcases mul_eq_zero.mp hz with h | h
    · left; simpa [h] using F
    · right; simpa [h] using H
  · exact (enz hz).elim
private theorem rc (j : G) : (realPart e).coeff j = (v j.toAdd / 4).re := by
  change (e.coeff j).re = _
  rw [ec]
end C4Witness

open C4Witness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485597.main) := by
  intro hall
  have hs : ∀ j : G, e.coeff j⁻¹ = star (e.coeff j) := by
    intro j
    change e.coeff (Multiplicative.ofAdd (-j.toAdd)) = _
    simp only [C4Witness.ec, toAdd_ofAdd]
    generalize j.toAdd = k
    fin_cases k <;> norm_num [v, Fin.neg_def, Fin.val_ofNat, Complex.star_def]
  have h := (hall G e C4Witness.prim hs).1
  have q := congrArg (fun x : MonoidAlgebra ℝ G => x.coeff (Multiplicative.ofAdd 0)) h
  change (_ * _ : MonoidAlgebra ℝ G).coeff (Multiplicative.ofAdd 0) = (realPart e).coeff (Multiplicative.ofAdd 0) at q
  rw [C4Witness.conv, Fin.sum_univ_four] at q
  norm_num [C4Witness.rc, v, Fin.neg_def, Fin.val_ofNat, Complex.div_re, Complex.normSq_apply] at q
