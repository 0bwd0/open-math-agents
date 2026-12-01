import OMAStatements.S_mo_471538
import Mathlib
open OMA.S_mo_471538
private lemma pre_shift (w : W) (r j s : Fin 2) (x : V) (t : ℝ) :
    pre (shift w r j t) x s = pre w x s + t * (if s = r then x j else 0) := by
  by_cases h : s = r
  · subst s
    simp [pre, shift, add_mul, Finset.sum_add_distrib, ite_mul]
  · simp [pre, shift, h]
theorem OMA.solution : type_of% @OMA.S_mo_471538.main := by
  intro n X Y σ w hd η
  have hg : grad (cost σ X Y) w = back σ X Y w := by
    ext r j
    apply HasDerivAt.deriv
    unfold cost
    apply HasDerivAt.fun_sum
    intro i _
    let b := fun s => 2 * (net σ w (X i) s - Y i s) * deriv σ (pre w (X i) s) * X i j
    change HasDerivAt _ (b r) 0
    have hs (s : Fin 2) : HasDerivAt (fun t => (Y i s - net σ (shift w r j t) (X i) s)^2) (if s = r then b s else 0) 0 := by
      let u := pre w (X i) s
      let v := if s = r then X i j else 0
      have h1 : HasDerivAt (fun t : ℝ => u + t * v) v 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u)
      have h2 : HasDerivAt σ (deriv σ u) (u + 0 * v) := by simpa using (hd i s).hasDerivAt
      have h3 := ((h2.comp 0 h1).const_sub (Y i s)).pow 2
      have he : (if s = r then b s else 0) = (↑(2 : ℕ) : ℝ) * (Y i s - σ (u + 0*v))^(2-1 : ℕ) * -(deriv σ u * v) := by
        by_cases h : s = r <;> simp [b, u, v, h, net] <;> ring
      simp only [net, pre_shift, he]
      exact h3
    simpa using (HasDerivAt.fun_sum (u := Finset.univ) (fun s _ => hs s))
  exact ⟨hg, by intro x r; rw [hg]; rfl⟩
