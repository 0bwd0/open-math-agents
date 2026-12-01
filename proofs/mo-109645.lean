import OMAStatements.S_mo_109645

open OMA.S_mo_109645
open scoped Manifold ContDiff

private lemma range_connectedComponent_eq_univ
    {P G : Type*} [TopologicalSpace P] [Group G] [MulAction G P]
    (hact : ∀ g : G, Continuous (fun p : P => g • p))
    (f : P → ℝ) (hf_loc : IsLocalHomeomorph f) (hf_surj : Function.Surjective f)
    (hf_inv : ∀ (g : G) (p : P), f (g • p) = f p)
    (hfib : ∀ p q : P, f p = f q → ∃ g : G, g • p = q)
    (p₀ : P) :
    f '' connectedComponent p₀ = Set.univ := by
  let C := connectedComponent p₀
  have hne : (f '' C).Nonempty := ⟨f p₀, p₀, mem_connectedComponent, rfl⟩
  have hopen : IsOpen (f '' C) := by
    rw [isOpen_iff_forall_mem_open]
    rintro _ ⟨p, hpC, rfl⟩
    obtain ⟨e, hpe, rfl_e⟩ := hf_loc p
    have htarget : e.target ∈ nhds (f p) :=
      e.open_target.mem_nhds (by rw [rfl_e]; exact e.map_source hpe)
    rw [Metric.mem_nhds_iff] at htarget
    obtain ⟨δ, hδ, hball⟩ := htarget
    let U : Set P := e.symm '' Metric.ball (f p) δ
    have hU_pre : IsPreconnected U :=
      (convex_ball (f p) δ).isPreconnected.image _ (e.continuousOn_symm.mono hball)
    have hpU : p ∈ U := ⟨f p, Metric.mem_ball_self hδ, by rw [rfl_e]; exact e.left_inv hpe⟩
    have hUC : U ⊆ C := by
      have hconn_p : connectedComponent p = C := (connectedComponent_eq hpC).symm
      rw [← hconn_p]
      exact hU_pre.subset_connectedComponent hpU
    have himg : Metric.ball (f p) δ ⊆ f '' C := by
      intro y hy
      refine ⟨e.symm y, hUC ⟨y, hy, rfl⟩, ?_⟩
      rw [rfl_e]
      exact e.right_inv (hball hy)
    exact ⟨Metric.ball (f p) δ, himg, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
  have hclosed : IsClosed (f '' C) := by
    rw [← closure_subset_iff_isClosed]
    intro y hy
    obtain ⟨q, rfl⟩ := hf_surj y
    obtain ⟨e, hqe, rfl_e⟩ := hf_loc q
    have htarget : e.target ∈ nhds (f q) :=
      e.open_target.mem_nhds (by rw [rfl_e]; exact e.map_source hqe)
    rw [Metric.mem_nhds_iff] at htarget
    obtain ⟨δ, hδ, hball⟩ := htarget
    rw [Metric.mem_closure_iff] at hy
    obtain ⟨z, ⟨p₁, hp₁C, rfl⟩, hdist⟩ := hy δ hδ
    have hz_ball : f p₁ ∈ Metric.ball (f q) δ := by
      simpa [Metric.mem_ball, dist_comm] using hdist
    let q₁ : P := e.symm (f p₁)
    have hfq₁ : f q₁ = f p₁ := by
      have hr := e.right_inv (hball hz_ball)
      rw [← rfl_e] at hr
      exact hr
    obtain ⟨g, hg⟩ := hfib p₁ q₁ hfq₁.symm
    let Uq : Set P := e.symm '' Metric.ball (f q) δ
    have hUq_pre : IsPreconnected Uq :=
      (convex_ball (f q) δ).isPreconnected.image _ (e.continuousOn_symm.mono hball)
    let V : Set P := (fun r : P => g⁻¹ • r) '' Uq
    have hV_pre : IsPreconnected V := hUq_pre.image _ (hact g⁻¹).continuousOn
    have hp₁V : p₁ ∈ V := by
      refine ⟨q₁, ⟨f p₁, hz_ball, rfl⟩, ?_⟩
      dsimp only
      rw [← hg, inv_smul_smul]
    have hVC : V ⊆ C := by
      have hconn_p₁ : connectedComponent p₁ = C := (connectedComponent_eq hp₁C).symm
      rw [← hconn_p₁]
      exact hV_pre.subset_connectedComponent hp₁V
    have hqUq : q ∈ Uq := ⟨f q, Metric.mem_ball_self hδ, by rw [rfl_e]; exact e.left_inv hqe⟩
    refine ⟨g⁻¹ • q, hVC ⟨q, hqUq, rfl⟩, ?_⟩
    exact hf_inv g⁻¹ q
  rcases isClopen_iff.mp ⟨hclosed, hopen⟩ with h | h
  · exact absurd h hne.ne_empty
  · exact h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109645.main) := by
  rintro ⟨B⟩
  letI := B.topology
  letI := B.charted
  letI := B.action
  have ha_loc : IsLocalHomeomorph B.a := B.a_local.isLocalHomeomorph
  have hb_loc : IsLocalHomeomorph B.b := B.b_local.isLocalHomeomorph
  have hact_cont : ∀ gh : Direct × Twisted, Continuous (fun p : B.P => gh • p) :=
    fun gh => (B.smooth_action gh).continuous
  let c₁ : C3 := Multiplicative.ofAdd (1 : ZMod 3)
  let g₀ : Direct := (c₁, 1)
  have hg₀_ne : g₀ ≠ 1 := by
    intro h
    have hc : c₁ = 1 := congrArg Prod.fst h
    have h1 : (1 : ZMod 3) = 0 := congrArg Multiplicative.toAdd hc
    revert h1; decide
  have hg₀_pow : g₀ ^ 3 = 1 := by
    ext
    · change (c₁ ^ 3 : C3) = 1
      apply Multiplicative.toAdd.injective
      simp only [c₁, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one]
      decide
    · simp [g₀]
  have hg₀_quot : directQuotient g₀ = 1 := rfl
  have hex_h : ∀ p : B.P, ∃! h : Twisted, ((1 : Direct), h) • p = (g₀, (1 : Twisted)) • p := by
    intro p
    refine B.right_principal p ((g₀, (1 : Twisted)) • p) ?_
    have ha := B.a_eq g₀ (1 : Twisted) p
    rw [hg₀_quot] at ha
    simpa using ha.symm
  choose h hh_eq hh_uniq using hex_h
  dsimp only at hh_eq hh_uniq
  have hh_quot : ∀ p : B.P, twistedQuotient (h p) = 1 := by
    intro p
    have hbe := congrArg B.b (hh_eq p)
    have hb1 := B.b_eq 1 (h p) p
    have hb2 := B.b_eq g₀ 1 p
    have hbe' : B.b p + ((twistedQuotient (h p)).toAdd : ℝ) =
        B.b p + ((twistedQuotient 1).toAdd : ℝ) := by
      calc B.b p + ((twistedQuotient (h p)).toAdd : ℝ)
          = B.b (((1 : Direct), h p) • p) := hb1.symm
        _ = B.b ((g₀, (1 : Twisted)) • p) := hbe
        _ = B.b p + ((twistedQuotient 1).toAdd : ℝ) := hb2
    have h1 : (twistedQuotient (1 : Twisted)).toAdd = 0 := rfl
    rw [h1, Int.cast_zero, add_zero] at hbe'
    have hzero : ((twistedQuotient (h p)).toAdd : ℝ) = 0 := by linarith
    have hzInt : (twistedQuotient (h p)).toAdd = 0 := Int.cast_eq_zero.mp hzero
    exact Multiplicative.toAdd.injective hzInt
  have hh_ne : ∀ p : B.P, h p ≠ 1 := by
    intro p hp1
    have hact1 : (g₀, (1 : Twisted)) • p = p := by
      calc (g₀, (1 : Twisted)) • p = ((1 : Direct), h p) • p := (hh_eq p).symm
        _ = (1 : Direct × Twisted) • p := by rw [hp1]; rfl
        _ = p := one_smul (Direct × Twisted) p
    obtain ⟨g, _, hg_uniq⟩ := B.left_principal p p rfl
    exact hg₀_ne ((hg_uniq g₀ hact1).trans (hg_uniq 1 (one_smul _ p)).symm)
  let hmul : ∀ (g₁ g₂ : Direct) (t₁ t₂ : Twisted) (q : B.P),
      (g₁, t₁) • ((g₂, t₂) • q) = (g₁ * g₂, t₁ * t₂) • q :=
    fun _ _ _ _ _ => (mul_smul _ _ _).symm
  have hh_pow : ∀ p : B.P, (h p) ^ 3 = 1 := by
    intro p
    have h2 : ((1 : Direct), (h p) ^ 2) • p = (g₀ ^ 2, (1 : Twisted)) • p := by
      calc ((1 : Direct), (h p) ^ 2) • p
          = ((1 : Direct), h p) • (((1 : Direct), h p) • p) := by
            rw [hmul]; congr 1; ext <;> simp [sq]
        _ = ((1 : Direct), h p) • ((g₀, (1 : Twisted)) • p) := by rw [hh_eq p]
        _ = (g₀, (1 : Twisted)) • (((1 : Direct), h p) • p) := by
            rw [hmul, hmul]; congr 1; ext <;> simp
        _ = (g₀, (1 : Twisted)) • ((g₀, (1 : Twisted)) • p) := by rw [hh_eq p]
        _ = (g₀ ^ 2, (1 : Twisted)) • p := by
            rw [hmul]
            simp [sq]
    have h3 : ((1 : Direct), (h p) ^ 3) • p = p := by
      calc ((1 : Direct), (h p) ^ 3) • p
          = ((1 : Direct), h p) • (((1 : Direct), (h p) ^ 2) • p) := by
            rw [hmul]
            simp [pow_succ']
        _ = ((1 : Direct), h p) • ((g₀ ^ 2, (1 : Twisted)) • p) := by rw [h2]
        _ = (g₀ ^ 2, (1 : Twisted)) • (((1 : Direct), h p) • p) := by
            rw [hmul, hmul]
            congr 1
            apply Prod.ext
            · simp
            · simp
        _ = (g₀ ^ 2, (1 : Twisted)) • ((g₀, (1 : Twisted)) • p) := by rw [hh_eq p]
        _ = (g₀ ^ 3, (1 : Twisted)) • p := by
            rw [hmul]
            simp [pow_succ', mul_assoc]
        _ = p := by rw [hg₀_pow]; exact one_smul _ p
    exact (B.right_principal p p rfl).unique h3 (one_smul _ p)
  have hh_open : ∀ h₀ : Twisted, IsOpen {p : B.P | h p = h₀} := by
    intro h₀
    rw [isOpen_iff_forall_mem_open]
    intro p₀ hp₀
    change h p₀ = h₀ at hp₀
    subst hp₀
    let r := (g₀, (1 : Twisted)) • p₀
    obtain ⟨e, hre, rfl_e⟩ := ha_loc r
    let U := ((fun q : B.P => ((1 : Direct), h p₀) • q) ⁻¹' e.source) ∩
      ((fun q : B.P => (g₀, (1 : Twisted)) • q) ⁻¹' e.source)
    have hU_open : IsOpen U :=
      (e.open_source.preimage (hact_cont (1, h p₀))).inter
        (e.open_source.preimage (hact_cont (g₀, 1)))
    have hp₀U : p₀ ∈ U := ⟨Set.mem_preimage.mpr (by
      change ((1 : Direct), h p₀) • p₀ ∈ e.source
      rw [hh_eq p₀]; exact hre), hre⟩
    refine ⟨U, fun q hq => ?_, hU_open, hp₀U⟩
    have ha_eq : B.a (((1 : Direct), h p₀) • q) = B.a ((g₀, (1 : Twisted)) • q) := by
      rw [B.a_eq 1 (h p₀) q, B.a_eq g₀ 1 q, hg₀_quot]
      rfl
    have he_eq : e (((1 : Direct), h p₀) • q) = e ((g₀, (1 : Twisted)) • q) := by
      simpa [← rfl_e] using ha_eq
    have hpt_eq : ((1 : Direct), h p₀) • q = (g₀, (1 : Twisted)) • q :=
      e.injOn hq.1 hq.2 he_eq
    exact (hh_uniq q (h p₀) (by exact hpt_eq)).symm
  obtain ⟨p₀⟩ := B.a_surjective 0
  let C := connectedComponent p₀
  have hh_const : ∀ q ∈ C, h q = h p₀ := by
    intro q hqC
    let U := {p : B.P | h p = h p₀}
    let V := ⋃ h₁ ∈ ({h' : Twisted | h' ≠ h p₀} : Set Twisted), {p : B.P | h p = h₁}
    have hU_open : IsOpen U := hh_open (h p₀)
    have hV_open : IsOpen V := isOpen_biUnion fun h₁ _ => hh_open h₁
    have hdisj : Disjoint U V := by
      rw [Set.disjoint_left]
      intro p hpU hpV
      simp only [V, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hpV
      rcases hpV with ⟨h₁, hne, hp1⟩
      exact hne (hp1.symm.trans hpU)
    have hcov : C ⊆ U ∪ V := by
      intro p _
      by_cases hp : h p = h p₀
      · exact Or.inl hp
      · exact Or.inr (Set.mem_biUnion hp rfl)
    have hneCU : (C ∩ U).Nonempty := ⟨p₀, mem_connectedComponent, rfl⟩
    exact isPreconnected_connectedComponent.subset_left_of_subset_union
      hU_open hV_open hdisj hcov hneCU hqC
  let dAct : MulAction Direct B.P :=
    { smul := fun g p => (g, (1 : Twisted)) • p
      one_smul := fun p => one_smul (Direct × Twisted) p
      mul_smul := fun g₁ g₂ p => by
        change (g₁ * g₂, (1 : Twisted)) • p = (g₁, (1 : Twisted)) • ((g₂, (1 : Twisted)) • p)
        rw [← mul_smul]
        rfl }
  have hb_univ : B.b '' C = Set.univ := by
    refine @range_connectedComponent_eq_univ B.P Direct B.topology _ dAct
      (fun g => hact_cont (g, 1)) B.b hb_loc B.b_surjective
      (fun g p => by
        change B.b ((g, (1 : Twisted)) • p) = B.b p
        rw [B.b_eq g 1 p]
        simp [twistedQuotient])
      (fun p q hpq => by
        obtain ⟨g, hg, _⟩ := B.left_principal p q hpq
        exact ⟨g, hg⟩)
      p₀
  let t₀ : Twisted := SemidirectProduct.mk 1 (Multiplicative.ofAdd (1 : ℤ))
  have ht₀_quot : twistedQuotient t₀ = Multiplicative.ofAdd (1 : ℤ) := rfl
  have hbq : B.b (((1 : Direct), t₀) • p₀) ∈ B.b '' C := by rw [hb_univ]; trivial
  rcases hbq with ⟨q, hqC, hbq_eq⟩
  obtain ⟨g, hg_eq, _⟩ := B.left_principal (((1 : Direct), t₀) • p₀) q hbq_eq.symm
  have hgt_q : (g, t₀) • p₀ = q := by
    calc (g, t₀) • p₀ = (g * (1 : Direct), (1 : Twisted) * t₀) • p₀ := by simp
      _ = (g, (1 : Twisted)) • (((1 : Direct), t₀) • p₀) := (hmul g 1 1 t₀ p₀).symm
      _ = q := hg_eq
  have h_conj : t₀ * h p₀ * t₀⁻¹ = h q := by
    refine hh_uniq q (t₀ * h p₀ * t₀⁻¹) ?_
    calc ((1 : Direct), t₀ * h p₀ * t₀⁻¹) • q
        = ((1 : Direct), t₀ * h p₀ * t₀⁻¹) • ((g, t₀) • p₀) := by rw [← hgt_q]
      _ = ((1 : Direct) * g, (t₀ * h p₀ * t₀⁻¹) * t₀) • p₀ :=
          hmul 1 g (t₀ * h p₀ * t₀⁻¹) t₀ p₀
      _ = (g * (1 : Direct), t₀ * h p₀) • p₀ := by
          congr 1
          apply Prod.ext
          · simp
          · exact inv_mul_cancel_right (t₀ * h p₀) t₀
      _ = (g, t₀) • (((1 : Direct), h p₀) • p₀) := (hmul g 1 t₀ (h p₀) p₀).symm
      _ = (g, t₀) • ((g₀, (1 : Twisted)) • p₀) := by rw [hh_eq p₀]
      _ = (g * g₀, t₀ * (1 : Twisted)) • p₀ := hmul g g₀ t₀ 1 p₀
      _ = (g₀ * g, (1 : Twisted) * t₀) • p₀ := by
          congr 1; apply Prod.ext
          · exact mul_comm g g₀
          · simp
      _ = (g₀, (1 : Twisted)) • ((g, t₀) • p₀) := (hmul g₀ g 1 t₀ p₀).symm
      _ = (g₀, (1 : Twisted)) • q := by rw [hgt_q]
  have h_eq_conj : t₀ * h p₀ * t₀⁻¹ = h p₀ := h_conj.trans (hh_const q hqC)
  have h_comm : t₀ * h p₀ = h p₀ * t₀ := by
    calc t₀ * h p₀ = (t₀ * h p₀ * t₀⁻¹) * t₀ := by simp [mul_assoc]
      _ = h p₀ * t₀ := by rw [h_eq_conj]
  have h_right : (h p₀).right = 1 := by
    simpa [twistedQuotient, SemidirectProduct.rightHom_eq_right] using hh_quot p₀
  have hc_inv : ((h p₀).left)⁻¹ = (h p₀).left := by
    have hL := congrArg SemidirectProduct.left h_comm
    rw [SemidirectProduct.mul_def, SemidirectProduct.mul_def] at hL
    have h_tw1 : twist t₀.right (h p₀).left = ((h p₀).left)⁻¹ := by
      have ht1 : t₀.right = Multiplicative.ofAdd (1 : ℤ) := rfl
      rw [ht1]
      rfl
    have h_tw2 : twist (h p₀).right t₀.left = 1 := by
      rw [h_right, map_one]
    have h_t1 : t₀.left = 1 := rfl
    rw [h_t1, one_mul, h_tw1, h_tw2, mul_one] at hL
    exact hL
  have hc2 : (h p₀).left ^ 2 = 1 := by
    rw [sq]
    nth_rw 1 [← hc_inv]
    rw [inv_mul_cancel]
  have hc3 : (h p₀).left ^ 3 = 1 := by
    have hp_eq : h p₀ = SemidirectProduct.mk (h p₀).left 1 := by
      apply SemidirectProduct.ext <;> simp [h_right]
    have hpow := congrArg SemidirectProduct.left (hh_pow p₀)
    have hp3 : (SemidirectProduct.mk (h p₀).left (1 : Z) : Twisted) ^ 3 =
        (SemidirectProduct.mk ((h p₀).left ^ 3) (1 : Z) : Twisted) := by
      have hm : ∀ a b : C3, (SemidirectProduct.mk a (1 : Z) : Twisted) *
          (SemidirectProduct.mk b (1 : Z) : Twisted) =
          (SemidirectProduct.mk (a * b) (1 : Z) : Twisted) := fun a b => by
        rw [SemidirectProduct.mul_def]; simp
      rw [pow_three, pow_three, hm, hm]
    rw [hp_eq, hp3] at hpow
    simpa using hpow
  have hc1 : (h p₀).left = 1 := by
    calc (h p₀).left = (h p₀).left ^ 3 * ((h p₀).left ^ 2)⁻¹ := by
          rw [pow_succ' _ 2, mul_assoc, mul_inv_cancel, mul_one]
      _ = 1 := by rw [hc3, hc2, inv_one, mul_one]
  apply hh_ne p₀
  apply SemidirectProduct.ext <;> simp [hc1, h_right]
