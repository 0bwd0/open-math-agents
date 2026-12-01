import OMAStatements.S_mo_303349
import Mathlib
open OMA.S_mo_303349 Filter Topology
private abbrev V := ℂ × ℂ
private def X : Set V := {p | p.2 ^ 2 = p.1 ^ 3}
private noncomputable def f (p : X) := p.val.2 / p.val.1
private lemma sqf (p : X) : f p ^ 2 = p.val.1 := by
  have h := p.property
  change p.val.2 ^ 2 = p.val.1 ^ 3 at h
  by_cases hx : p.val.1 = 0
  · simp [f,hx]
  · rw [f,div_pow,h]; field_simp
private def c (t : ℂ) : X := ⟨(t^2,t^3), by change (t^3)^2=(t^2)^3; ring⟩
private lemma fc (t : ℂ) : f (c t) = t := by
  change t^3 / t^2 = t
  by_cases h : t = 0
  · simp [h]
  · field_simp
private lemma af (p : V) : AnalyticAt ℂ Prod.fst p := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p
private lemma asnd (p : V) : AnalyticAt ℂ Prod.snd p := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303349.main) := by
  intro H
  let Y : Set V := {0}
  have aX : AnalyticSet X := by
    intro p hp
    refine ⟨1, fun _ q => q.2^2-q.1^3, fun _ => ((asnd p).pow 2).sub ((af p).pow 3), ?_⟩
    filter_upwards with q; simp [X,sub_eq_zero]
  have aY : AnalyticSet Y := by
    intro p hp
    refine ⟨2, ![Prod.fst,Prod.snd], ?_, ?_⟩
    · intro i; fin_cases i
      · exact af p
      · exact asnd p
    · filter_upwards with q; simp [Y,Fin.forall_fin_two,Prod.ext_iff]
  have cont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    by_cases h : p.val.1 = 0
    · have hz : f p = 0 := by simp [f,h]
      apply Metric.continuousAt_iff.mpr
      intro ε he
      have ht : ContinuousAt (fun q : X => q.val.1) p := by fun_prop
      obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp ht (ε^2) (sq_pos_of_pos he)
      refine ⟨δ,hd,fun {q} hq => ?_⟩
      have h1 := hδ hq
      simp only [h,dist_zero_right] at h1
      rw [← sqf q,norm_pow] at h1
      rw [hz,dist_zero_right]; nlinarith [norm_nonneg (f q)]
    · exact (continuousAt_snd.comp continuous_subtype_val.continuousAt).div (continuousAt_fst.comp continuous_subtype_val.continuousAt) h
  have off : ∀ p : X, p.val ∉ Y → HoloAt f p := by
    intro p hp
    have hn : p.val.1 ≠ 0 := by
      intro hz
      have hh := p.property
      change p.val.2^2 = p.val.1^3 at hh
      simp [hz] at hh
      exact hp (Prod.ext hz hh)
    exact ⟨fun q => q.2/q.1, (asnd _).div (af _) hn, Eventually.of_forall fun _ => rfl⟩
  obtain ⟨g,hg,he⟩ := H V X Y aX aY (by intro p hp; have : p=0 := hp; simp [this,X]) isClosed_singleton f cont off (c 0)
  have hc : Continuous c := by unfold c; fun_prop
  have e := hc.continuousAt.tendsto.eventually he
  have hd : HasDerivAt (fun t : ℂ => (t^2,t^3)) (0 : V) 0 := by
    change HasDerivAt _ ((0:ℂ),(0:ℂ)) _
    simpa using (hasDerivAt_pow 2 (0:ℂ)).prodMk (hasDerivAt_pow 3 (0:ℂ))
  have d := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd
  have d' : HasDerivAt (fun t : ℂ => t) 0 0 := by
    apply (show HasDerivAt (fun t : ℂ => g (t^2,t^3)) 0 0 by simpa [c,Function.comp_def] using d).congr_of_eventuallyEq
    filter_upwards [e] with t ht
    change f (c t) = g (t^2,t^3) at ht
    rwa [fc] at ht
  have := d'.unique (hasDerivAt_id (0:ℂ)); norm_num at this
