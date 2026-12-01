import OMAStatements.S_mo_361420
import Mathlib

open Set OMA.S_mo_361420
open scoped InnerProductSpace

private lemma forward {n : ℕ} {h : ℝ → E n} {v : ℝ → E n} {K b : ℝ} (hb : 0 ≤ b) (h0 : h 0 = 0) (hd : ∀ x ∈ Icc 0 b, HasDerivAt h (v x) x) (hv : ∀ x ∈ Icc 0 b, ‖v x‖ ≤ K * ‖h x‖) : h b = 0 := by
  let F := fun x : ℝ => Real.exp (-2*K*x) * ⟪h x, h x⟫_ℝ
  have D (x : ℝ) (hx : x ∈ Icc 0 b) := (((hasDerivAt_const x (-2*K)).mul (hasDerivAt_id x)).exp).mul ((hd x hx).inner ℝ (hd x hx))
  have M : AntitoneOn F (Icc 0 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
    · intro x hx; exact (D x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (D x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hm := interior_subset hx
      change deriv (fun x : ℝ => Real.exp (-2*K*x) * ⟪h x, h x⟫_ℝ) x ≤ 0
      have eq := (D x hm).deriv
      change deriv (fun x : ℝ => Real.exp (-2*K*x) * ⟪h x, h x⟫_ℝ) x = _ at eq
      rw [eq]
      have H := real_inner_le_norm (v x) (h x)
      have B := mul_le_mul_of_nonneg_right (hv x hm) (norm_nonneg (h x))
      rw [real_inner_comm (h x) (v x)] at H
      rw [real_inner_self_eq_norm_sq, real_inner_comm (h x) (v x)]
      simp only [zero_mul, zero_add, mul_one, id_eq, Pi.mul_apply]
      nlinarith only [mul_nonneg (le_of_lt (Real.exp_pos (-2*K*x))) (sub_nonneg.mpr (H.trans B))]
  have HH := M (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  by_contra hn
  have hp : 0 < Real.exp (-(2*K*b)) * ‖h b‖^2 := mul_pos (Real.exp_pos _) (pow_pos (norm_pos_iff.mpr hn) _)
  simp [F, h0] at HH
  exact (not_lt_of_ge HH) hp

theorem OMA.solution : type_of% @OMA.S_mo_361420.main := by
  intro n hn U hU V K hK p hp ε he f g hf hg df dg t ht
  let h := fun s => f s - g s
  let v := fun s => V (f s) - V (g s)
  have h0 : h 0 = 0 := by simp [h,hf,hg]
  have D (s) (hs : s ∈ Ioo (-ε) ε) : HasDerivAt h (v s) s := (df s hs).2.sub (dg s hs).2
  have B (s) (hs : s ∈ Ioo (-ε) ε) : ‖v s‖ ≤ K * ‖h s‖ := by
    simpa [v,h,dist_eq_norm] using hK.dist_le_mul _ (df s hs).1 _ (dg s hs).1
  apply sub_eq_zero.mp
  change h t = 0
  rcases le_total 0 t with ht0|ht0
  · have incl (x : ℝ) (hx : x ∈ Icc 0 t) : x ∈ Ioo (-ε) ε := ⟨by linarith [hx.1], hx.2.trans_lt ht.2⟩
    exact forward ht0 h0 (fun x hx => D x (incl x hx)) (fun x hx => B x (incl x hx))
  · have incl (x : ℝ) (hx : x ∈ Icc 0 (-t)) : -x ∈ Ioo (-ε) ε := ⟨by linarith [ht.1,hx.2], by linarith [hx.1]⟩
    have Q := forward (h := fun x => h (-x)) (v := fun x => -v (-x)) (K := K) (b := -t) (by linarith) (by simpa using h0) (fun x hx => by simpa [Function.comp_def] using (D (-x) (incl x hx)).scomp x (hasDerivAt_id x).neg) (fun x hx => by simpa using B (-x) (incl x hx))
    simpa using Q
