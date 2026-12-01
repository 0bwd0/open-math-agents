import OMAStatements.S_mo_218595
import Mathlib

open OMA.S_mo_218595 Filter Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218595.main) := by
  intro claim
  let f : ℝ → ℝ := fun x => 2 - Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt f (Real.exp (-x)) x := by
    simpa [f] using (((hasDerivAt_id x).neg.exp).const_sub 2)
  have bounds (x : ℝ) (hx : 0 ≤ x) : 1 ≤ f x ∧ f x ≤ 2 := by
    dsimp [f]
    constructor
    · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
    · linarith [Real.exp_pos (-x)]
  have hp (x : ℝ) (hx : x ∈ Ici (0:ℝ)) : 0 < f x := lt_of_lt_of_le zero_lt_one (bounds x hx).1
  have hr : ORegular f := by
    constructor
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using hp x hx
    · intro t ht
      refine ⟨1/2, 2, by norm_num, by norm_num, ?_⟩
      filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
      obtain ⟨h1,h2⟩ := bounds x hx
      obtain ⟨h3,h4⟩ := bounds (t*x) (mul_nonneg ht.le hx)
      constructor <;> linarith
  have hm : AntitoneOn (deriv f) (Ici (0:ℝ)) := by
    intro x _ y _ hxy
    rw [(hd x).deriv, (hd y).deriv]
    exact Real.exp_le_exp.mpr (neg_le_neg hxy)
  have h := claim 0 f le_rfl hp (fun x _ => (hd x).differentiableAt.differentiableWithinAt) hr ⟨0, le_rfl, Or.inr hm⟩
  obtain ⟨c,C,hc,_,he⟩ := h.2 2 (by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.mp he
  let x := max A (-Real.log c) + 1
  have hx : A ≤ x := by dsimp [x]; linarith [le_max_left A (-Real.log c)]
  have hx' : -x < Real.log c := by dsimp [x]; linarith [le_max_right A (-Real.log c)]
  have hh := (hA x hx).1
  rw [(hd x).deriv, (hd (2*x)).deriv, show -(2*x) = -x + -x by ring, Real.exp_add] at hh
  have hh' := le_of_mul_le_mul_right hh (Real.exp_pos (-x))
  have hlt := Real.exp_lt_exp.mpr hx'
  rw [Real.exp_log hc] at hlt
  exact (not_lt_of_ge hh') hlt
