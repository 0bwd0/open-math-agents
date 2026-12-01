import OMAStatements.S_mo_361276
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_361276.main := by
  intro n _ ⟨f, h⟩
  have hc : Continuous (fun t => f t) := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hs := f.symm.surjective.iterate n
  obtain ⟨u, hu⟩ := hs (-1)
  obtain ⟨v, hv⟩ := hs 1
  let a := min u v - 1
  let b := max u v + 1
  have au : a < u := by dsimp [a]; linarith [min_le_left u v]
  have av : a < v := by dsimp [a]; linarith [min_le_right u v]
  have ub : u < b := by dsimp [b]; linarith [le_max_left u v]
  have vb : v < b := by dsimp [b]; linarith [le_max_right u v]
  have hd (x : ℝ) (ax : a < x) (xb : x < b) := (h x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (lt_trans ax xb) x ⟨ax.le, xb.le⟩)
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (au.trans ub).le hc.continuousOn f.injective.injOn with hm | hm
  · have H := hm.monotoneOn.derivWithin_nonneg (x := u)
    rw [hd u au ub, hu] at H
    norm_num at H
  · have H := hm.antitoneOn.derivWithin_nonpos (x := v)
    rw [hd v av vb, hv] at H
    norm_num at H
