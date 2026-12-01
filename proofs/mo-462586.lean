import OMAStatements.S_mo_462586
import Mathlib

open OMA.S_mo_462586

private lemma convFT {p : ℕ} [NeZero p] (D : ZMod p → ℝ) (k : ZMod p) :
    ZMod.dft (fun x => (conv D D x : ℂ)) k = (ZMod.dft (fun x => (D x : ℂ)) k)^2 := by
  simp only [ZMod.dft_apply, smul_eq_mul, conv, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, pow_two]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight y) (fun x : ZMod p => ZMod.stdAddChar (-(x*k)) * ((D y : ℂ) * (D (x-y) : ℂ)))]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
  apply Finset.sum_congr rfl
  intro x _
  ring

private lemma atZero {p : ℕ} [NeZero p] (D : ZMod p → ℝ) :
    ZMod.dft (fun x => (D x : ℂ)) 0 = ((∑ x, D x : ℝ) : ℂ) := by
  simp [ZMod.dft_apply]

theorem OMA.solution : type_of% @OMA.S_mo_462586.main := by
  intro p inst hp Q hQ
  constructor
  · rintro ⟨D, hd, rfl⟩
    refine ⟨ZMod.dft (fun x => (D x : ℂ)), ?_, fun k => (convFT D k).symm, ?_⟩
    · rw [atZero, hd.2]; norm_num
    · intro x
      simp [hd.1]
  · rintro ⟨r, hr, hs, hpos⟩
    let D := fun x => (ZMod.dft.symm r x).re
    have he : (fun x => (D x : ℂ)) = ZMod.dft.symm r := by
      funext x
      apply Complex.ext
      · rfl
      · exact (hpos x).1.symm
    have hf : ZMod.dft (fun x => (D x : ℂ)) = r := by rw [he, LinearEquiv.apply_symm_apply]
    refine ⟨D, ⟨fun x => (hpos x).2, ?_⟩, ?_⟩
    · have h := congrFun hf 0
      rw [atZero, hr] at h
      exact_mod_cast h
    · have h : (fun x => (conv D D x : ℂ)) = fun x => (Q x : ℂ) := by
        apply ZMod.dft.injective
        funext k
        rw [convFT, hf, hs]
      funext x
      exact Complex.ofReal_injective (congrFun h x)
