import OMAStatements.S_mo_354649
import Mathlib

open OMA.S_mo_354649

private def coin (a : ℝ) (x : Word) : ℝ :=
  (x.map (fun b => if b then 1-a else a)).prod

private lemma coinLaw (a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) : TreeLaw (coin a) := by
  refine ⟨by simp [coin], ?_, ?_⟩
  · intro x
    induction x with
    | nil => simp [coin]
    | cons b x ih =>
      cases b <;> simp only [coin, List.map_cons, Bool.false_eq_true, ↓reduceIte, List.prod_cons] at * <;> apply mul_nonneg _ ih <;> linarith
  · intro x
    simp [coin, List.map_append, List.prod_append]
    ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354649.main) := by
  rintro ⟨K, hK, h⟩
  let c := Real.exp (-(1/(32*K)))
  have hc : 0 < c := Real.exp_pos _
  have hc' : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  specialize h (coin (1/2)) (coin (1/4)) (coinLaw _ (by norm_num) (by norm_num)) (coinLaw _ (by norm_num) (by norm_num)) {[]} c hc hc' (by
    intro x hx
    obtain rfl : x = [] := hx
    simpa [coin] using And.intro hc' hc')
  have hl := ENNReal.le_tsum (f := fun x : ({[]} : Set Word) => loss (coin (1/2)) (coin (1/4)) x) (⟨[], rfl⟩ : ({[]} : Set Word))
  have hh := hl.trans h
  have hval : K * (-Real.log c) = 1/32 := by
    simp only [c, Real.log_exp, neg_neg]
    field_simp
  rw [hval] at hh
  norm_num [loss, coin, ENNReal.ofReal_le_ofReal_iff] at hh
