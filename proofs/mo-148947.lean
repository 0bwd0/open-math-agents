import OMAStatements.S_mo_148947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m hm g h hg hh L c hL hc hLip hGrowth
  choose s hs using hGrowth
  refine ⟨s, Metric.continuous_iff.mpr ?_, ?_⟩
  · intro u ε hε
    refine ⟨ε * c / (L+1), by positivity, ?_⟩
    intro v hv
    have ha := hs u (s v)
    have hb := hs v (s u)
    rw [dist_comm (s u) (s v)] at ha
    have hi : 2*c*(dist (s v) (s u))^2 ≤ (u-v)*(g (s v)-g (s u)) := by linarith only [ha,hb]
    have hj := le_abs_self ((u-v)*(g (s v)-g (s u)))
    rw [abs_mul, ← Real.dist_eq, dist_comm u v] at hj
    have hk := mul_le_mul_of_nonneg_left (hLip (s v) (s u)) (dist_nonneg (x := v) (y := u))
    have hz := hi.trans (hj.trans hk)
    by_contra! hn
    have hd : 0 < dist (s v) (s u) := hε.trans_le hn
    have ht : (2*c*dist (s v) (s u))*dist (s v) (s u) ≤ (dist v u * L)*dist (s v) (s u) := by linarith only [hz]
    have ht' := (le_of_mul_le_mul_right ht hd)
    have hv' := (lt_div_iff₀ (by positivity : 0 < L+1)).mp hv
    nlinarith [dist_nonneg (x := v) (y := u), mul_nonneg hc.le (sub_nonneg.mpr hn)]
  · intro w x
    constructor
    · intro hx
      have h1 := hx (s w)
      have h2 := hs w x
      have hz : dist (s w) x = 0 := by
        by_contra hn
        have hp : 0 < c * (dist (s w) x)^2 := mul_pos hc (sq_pos_of_ne_zero hn)
        linarith
      exact (dist_eq_zero.mp hz).symm
    · rintro rfl y
      linarith [hs w y, mul_nonneg hc.le (sq_nonneg (dist (s w) y))]
