import OMAStatements.S_mo_244105
import Mathlib
open Set Metric
noncomputable section
private abbrev H := lp (fun _ : ℂ => ℂ) 2
private def c (z : ℂ) : H := lp.single 2 z 4
private lemma sep {z w : ℂ} (h : z ≠ w) : 2 ≤ dist (c z) (c w) := by
  rw [dist_eq_norm]
  have hh := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (c z - c w) z
  norm_num [lp.coeFn_sub,c,lp.single_apply,Pi.single_eq_of_ne h] at hh ⊢
  linarith
private def U : Set H := ⋃ z, ball (c z) 1
private def V : Set (H × ℂ) := ball 0 1 ×ˢ univ
private def tag (x : H) : ℂ := by
  classical
  exact if h : ∃ z, x ∈ ball (c z) 1 then h.choose else 0
private lemma tag_eq {x : H} {z : ℂ} (hx : x ∈ ball (c z) 1) : tag x = z := by
  have hh : ∃ z, x ∈ ball (c z) 1 := ⟨z,hx⟩
  rw [tag, dif_pos hh]
  by_contra hn
  have hs := sep hn
  have ht := dist_triangle (c hh.choose) x (c z)
  have ha := hh.choose_spec
  rw [mem_ball] at ha hx
  rw [dist_comm (c hh.choose) x] at ht
  linarith
private def f (x : H) : H × ℂ := (x - c (tag x), tag x)
private lemma feq {x : H} {z : ℂ} (hx : x ∈ ball (c z) 1) : f x = (x - c z, z) := by simp [f, tag_eq hx]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244105.main) := by
  intro claim
  have ha : AnalyticOnNhd ℂ f U := by
    intro x hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    have ha : AnalyticAt ℂ (fun y : H => (y - c z,z)) x := (analyticAt_id.sub analyticAt_const).prod analyticAt_const
    apply ha.congr
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using (feq hy).symm
  have hb : BijOn f U V := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      rw [feq hz]
      exact ⟨by simpa [mem_ball, dist_eq_norm] using hz, mem_univ _⟩
    · intro x hx y hy h
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      obtain ⟨w,hw⟩ := mem_iUnion.mp hy
      rw [feq hz, feq hw, Prod.mk.injEq] at h
      obtain ⟨h,rfl⟩ := h
      exact sub_left_inj.mp h
    · rintro ⟨v,z⟩ hv
      have h : v + c z ∈ ball (c z) 1 := by simpa [mem_ball, dist_eq_norm] using hv.1
      exact ⟨_, mem_iUnion.mpr ⟨z,h⟩, by simp [feq h]⟩
  obtain ⟨g,hg,hl,_⟩ := claim H (H × ℂ) U V f (isOpen_iUnion fun _ => isOpen_ball) (isOpen_ball.prod isOpen_univ) ha hb
  have hc (z : ℂ) : g (0,z) = c z := by
    have h : c z ∈ ball (c z) 1 := mem_ball_self (by norm_num)
    have ht := hl (show c z ∈ U from mem_iUnion.mpr ⟨z,h⟩)
    simpa [feq h] using ht
  have hp : (0,0) ∈ V := ⟨mem_ball_self (by norm_num), trivial⟩
  have hcont : ContinuousAt c 0 := by
    have he : c = fun z => g (0,z) := funext fun z => (hc z).symm
    rw [he]
    exact (hg _ hp).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp hcont 1 (by norm_num)
  let z : ℂ := (δ / 2 : ℝ)
  have hz : z ≠ 0 := by dsimp [z]; exact_mod_cast (ne_of_gt (half_pos hδ))
  have hd : dist z 0 < δ := by simp [z, Real.norm_eq_abs, abs_of_pos hδ]; linarith
  have := hb hd
  linarith [sep hz]
