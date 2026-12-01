import OMAStatements.S_mo_413049
import Mathlib
open OMA.S_mo_413049 Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_413049.main := by
  intro D G f g hD _ _ hG _ hc hDG hf hg hb
  let F := fun w => f w + g w
  have hF : DifferentiableOn ℂ F G := hf.add hg
  have hd : ContinuousOn (deriv F) G := (hF.deriv hG).continuousOn
  let M := fun (b : ℂ) (r : ℝ) => sSup ((fun z => ‖deriv F z‖) '' closedBall b r)
  have hbound (b : ℂ) (r : ℝ) (h : closedBall b r ⊆ G) (x : ℂ) (hx : x ∈ closedBall b r) : ‖deriv F x‖ ≤ M b r :=
    le_csSup ((isCompact_closedBall b r).bddAbove_image (hd.norm.mono h)) ⟨x,hx,rfl⟩
  refine ⟨hc.of_isClosed_subset (isClosed_closure.sdiff (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball)) sdiff_subset, ?_, ?_⟩
  · intro b hx
    by_contra hn
    have hbf : b ∈ frontier D := ⟨hx.1, by rwa [hD.interior_eq]⟩
    obtain ⟨t, ht, htG⟩ := Metric.isOpen_iff.mp hG b (hDG hx.1)
    let r := t / 2
    have hr : 0 < r := half_pos ht
    have hrG : closedBall b r ⊆ G := (closedBall_subset_ball (half_lt_self ht)).trans htG
    have hM : 0 ≤ M b r := (norm_nonneg _).trans (hbound b r hrG b (mem_closedBall_self hr.le))
    have hpos : 0 < radius f g b r := lt_min hr (div_pos (sub_pos.mpr (hb b hbf)) (show 0 < 1 + M b r by linarith))
    apply hx.2
    simp only [mem_iUnion]
    exact ⟨b,hbf,r,hr,hrG,mem_ball_self hpos⟩
  · rintro z ⟨hz, hz0⟩
    refine ⟨subset_closure hz, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro b hbf r hr hrG hzball
    have hdist : ‖z-b‖ < radius f g b r := by simpa [mem_ball, dist_eq_norm] using hzball
    obtain ⟨hdr, hdg⟩ := lt_min_iff.mp hdist
    have hbb := mem_closedBall_self (x := b) hr.le
    have hM : 0 ≤ M b r := (norm_nonneg _).trans (hbound b r hrG b hbb)
    have hprod : ‖z-b‖ * (1 + M b r) < ‖f b‖ - ‖g b‖ := (lt_div_iff₀ (by linarith : 0 < 1 + M b r)).mp hdg
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun x hx => (hF x (hrG hx)).differentiableAt (hG.mem_nhds (hrG hx))) (hbound b r hrG) (convex_closedBall b r) hbb (show z ∈ closedBall b r by simpa [mem_closedBall, dist_eq_norm] using hdr.le)
    change F z = 0 at hz0
    rw [hz0, zero_sub, norm_neg] at hm
    have hgap : ‖f b‖ ≤ ‖F b‖ + ‖g b‖ := by simpa [F] using norm_sub_le (f b + g b) (g b)
    nlinarith [norm_nonneg (z-b)]
