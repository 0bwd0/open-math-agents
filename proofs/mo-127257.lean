import OMAStatements.S_mo_127257

open OMA.S_mo_127257

private def toHodge {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ComplexStructure V → Hodge V
  | ⟨J, hJJ⟩ =>
    let d1 : Submodule ℝ (V × V) :=
      { carrier := {p | p.2 = -J p.1}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change a.2 = -J a.1 at ha
          change b.2 = -J b.1 at hb
          change a.2 + b.2 = -J (a.1 + b.1)
          rw [map_add, neg_add, ha, hb]
        smul_mem' := fun c {a} ha => by
          change a.2 = -J a.1 at ha
          change c • a.2 = -J (c • a.1)
          rw [map_smul, ha, smul_neg] }
    let d2 : Submodule ℝ (V × V) :=
      { carrier := {p | p.2 = J p.1}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change a.2 = J a.1 at ha
          change b.2 = J b.1 at hb
          change a.2 + b.2 = J (a.1 + b.1)
          rw [map_add, ha, hb]
        smul_mem' := fun c {a} ha => by
          change a.2 = J a.1 at ha
          change c • a.2 = J (c • a.1)
          rw [map_smul, ha] }
    ⟨(d1, d2), by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [isCompl_iff]
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff, Submodule.eq_bot_iff]
          rintro ⟨x, y⟩ h
          rw [Submodule.mem_inf] at h
          rcases h with ⟨h1, h2⟩
          change y = -J x at h1
          change y = J x at h2
          have hJx : J x = 0 := by
            have hadd : J x + J x = 0 := by
              calc J x + J x = J x + (-y) := by rw [h1, neg_neg]
                _ = J x - J x := by rw [h2, sub_eq_add_neg]
                _ = 0 := sub_self _
            rw [← two_smul ℝ] at hadd
            exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp hadd
          have hx : x = 0 := by
            have h1 := hJJ x
            rw [hJx, map_zero, zero_eq_neg] at h1
            exact h1
          have hy : y = 0 := by rw [h2, hx, map_zero]
          exact Prod.ext hx hy
        · rw [codisjoint_iff, eq_top_iff]
          rintro ⟨x, y⟩ _
          let u1 : V × V := ((1 / 2 : ℝ) • (x + J y), (1 / 2 : ℝ) • (y - J x))
          let u2 : V × V := ((1 / 2 : ℝ) • (x - J y), (1 / 2 : ℝ) • (y + J x))
          have hu1 : u1 ∈ d1 := by
            change (1 / 2 : ℝ) • (y - J x) = -J ((1 / 2 : ℝ) • (x + J y))
            rw [map_smul, map_add, hJJ y, smul_sub, smul_add, smul_neg]
            abel
          have hu2 : u2 ∈ d2 := by
            change (1 / 2 : ℝ) • (y + J x) = J ((1 / 2 : ℝ) • (x - J y))
            rw [map_smul, map_sub, hJJ y, smul_add, smul_sub, smul_neg]
            abel
          have hsum : u1 + u2 = (x, y) := by
            ext
            · simp only [u1, u2, Prod.fst_add, ← smul_add]
              have : x + J y + (x - J y) = (2 : ℝ) • x := by
                rw [two_smul]; abel
              rw [this, smul_smul]; norm_num
            · simp only [u1, u2, Prod.snd_add, ← smul_add]
              have : y - J x + (y + J x) = (2 : ℝ) • y := by
                rw [two_smul]; abel
              rw [this, smul_smul]; norm_num
          rw [← hsum]
          exact Submodule.add_mem _ (Submodule.mem_sup_left hu1) (Submodule.mem_sup_right hu2)
      · intro x y h
        change y = -J x at h
        change x = -J (-y)
        rw [h, neg_neg, hJJ x, neg_neg]
      · intro x y h
        change y = J x at h
        change x = J (-y)
        rw [h, map_neg, hJJ x, neg_neg]
      · intro x y
        change y = -J x ↔ -y = J x
        exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [← neg_neg y, h]⟩⟩

private lemma hodge_exists_unique {V : Type*} [AddCommGroup V] [Module ℝ V] (h : Hodge V) :
    ∀ x : V, ∃! y : V, (x, y) ∈ h.val.1 := by
  rcases h with ⟨⟨d1, d2⟩, hcompl, _, _, hconj⟩
  intro x
  have hdisj : Disjoint d1 d2 := hcompl.disjoint
  have hcodisj : Codisjoint d1 d2 := hcompl.codisjoint
  have hex : ∃ y : V, (x, y) ∈ d1 := by
    have hmem : (x, (0 : V)) ∈ d1 ⊔ d2 := hcodisj.eq_top ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hmem
    rcases hmem with ⟨⟨x1, y1⟩, h1, ⟨x2, y2⟩, h2, hsum⟩
    have hfx : x1 + x2 = x := congrArg Prod.fst hsum
    have hfy : y1 + y2 = 0 := congrArg Prod.snd hsum
    have hy2 : y2 = -y1 := eq_neg_of_add_eq_zero_right hfy
    have hx12_d1 : (x1 - x2, (0 : V)) ∈ d1 := by
      have h2' : (x2, -y2) ∈ d1 := (hconj x2 (-y2)).mpr (by simpa using h2)
      have hsub := d1.sub_mem h1 h2'
      simpa [hy2, sub_self] using hsub
    have hx12_d2 : (x1 - x2, (0 : V)) ∈ d2 := by
      have h1' : (x1, -y1) ∈ d2 := (hconj x1 y1).mp h1
      have hsub := d2.sub_mem h1' h2
      simpa [hy2] using hsub
    have hx12_zero : (x1 - x2, (0 : V)) = 0 := by
      rw [← Submodule.mem_bot (R := ℝ), ← hdisj.eq_bot, Submodule.mem_inf]
      exact ⟨hx12_d1, hx12_d2⟩
    have hx12 : x1 = x2 := sub_eq_zero.mp (congrArg Prod.fst hx12_zero)
    have h2x1 : (2 : ℝ) • x1 = x := by
      rw [two_smul, ← hfx, hx12]
    refine ⟨(2 : ℝ) • y1, ?_⟩
    have hsm := d1.smul_mem (2 : ℝ) h1
    simpa [h2x1] using hsm
  rcases hex with ⟨y, hy⟩
  refine ⟨y, hy, fun y' hy' => ?_⟩
  have hsub1 : ((0 : V), y' - y) ∈ d1 := by
    have := d1.sub_mem hy' hy
    simpa using this
  have hsub2 : ((0 : V), y' - y) ∈ d2 := by
    have hneg : ((0 : V), -(y' - y)) ∈ d1 := by
      have := d1.neg_mem hsub1
      simpa using this
    have := (hconj 0 (-(y' - y))).mp hneg
    simpa using this
  have hzero : ((0 : V), y' - y) = 0 := by
    rw [← Submodule.mem_bot (R := ℝ), ← hdisj.eq_bot, Submodule.mem_inf]
    exact ⟨hsub1, hsub2⟩
  exact sub_eq_zero.mp (congrArg Prod.snd hzero)

private noncomputable def ofHodge {V : Type*} [AddCommGroup V] [Module ℝ V] (h : Hodge V) :
    ComplexStructure V := by
  classical
  let Jfun : V → V := fun x => -(Classical.choose (hodge_exists_unique h x))
  have hJ_mem : ∀ x, (x, -Jfun x) ∈ h.val.1 := fun x => by
    have hs := (Classical.choose_spec (hodge_exists_unique h x)).1
    simpa [Jfun] using hs
  have hJ_iff : ∀ x y, (x, y) ∈ h.val.1 ↔ y = -Jfun x := fun x y => by
    constructor
    · intro hy
      have hu := (Classical.choose_spec (hodge_exists_unique h x)).2 y hy
      simpa [Jfun] using hu
    · intro hy
      rw [hy]
      exact hJ_mem x
  let Jlin : V →ₗ[ℝ] V :=
    { toFun := Jfun
      map_add' := fun x y => by
        have hadd := h.val.1.add_mem (hJ_mem x) (hJ_mem y)
        rw [Prod.mk_add_mk, ← neg_add, hJ_iff] at hadd
        exact neg_inj.mp hadd.symm
      map_smul' := fun c x => by
        have hsm := h.val.1.smul_mem c (hJ_mem x)
        rw [Prod.smul_mk, smul_neg, hJ_iff] at hsm
        exact neg_inj.mp hsm.symm }
  refine ⟨Jlin, fun x => ?_⟩
  have hstab : (Jfun x, x) ∈ h.val.1 := by
    have := h.property.2.1 x (-Jfun x) (hJ_mem x)
    simpa using this
  rw [hJ_iff] at hstab
  change Jfun (Jfun x) = -x
  calc Jfun (Jfun x) = -(-Jfun (Jfun x)) := (neg_neg _).symm
    _ = -x := by rw [← hstab]

theorem OMA.solution : type_of% @OMA.S_mo_127257.main := by
  intro H _ _ _
  refine ⟨⟨toHodge, ofHodge, ?_, ?_⟩, ?_⟩
  · intro J
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hmem : (x, -(ofHodge (toHodge J)).val x) ∈ (toHodge J).val.1 := by
      change (x, -(-(Classical.choose (hodge_exists_unique (toHodge J) x)))) ∈ (toHodge J).val.1
      have hs := (Classical.choose_spec (hodge_exists_unique (toHodge J) x)).1
      simpa using hs
    change -(ofHodge (toHodge J)).val x = -J.val x at hmem
    exact neg_inj.mp hmem
  · intro h
    apply Subtype.ext
    apply Prod.ext
    · ext ⟨x, y⟩
      change y = -(ofHodge h).val x ↔ (x, y) ∈ h.val.1
      constructor
      · intro hy
        rw [hy]
        have hs := (Classical.choose_spec (hodge_exists_unique h x)).1
        simpa [ofHodge] using hs
      · intro hy
        have hu := (Classical.choose_spec (hodge_exists_unique h x)).2 y hy
        simpa [ofHodge] using hu
    · ext ⟨x, y⟩
      change y = (ofHodge h).val x ↔ (x, y) ∈ h.val.2
      have hconj := h.property.2.2.2 x (-y)
      rw [neg_neg] at hconj
      rw [← hconj]
      constructor
      · intro hy
        have hneg : -y = -(ofHodge h).val x := by rw [hy]
        rw [hneg]
        have hs := (Classical.choose_spec (hodge_exists_unique h x)).1
        simpa [ofHodge] using hs
      · intro hy
        have hu := (Classical.choose_spec (hodge_exists_unique h x)).2 (-y) hy
        have h1 : -y = -(ofHodge h).val x := by simpa [ofHodge] using hu
        exact neg_inj.mp h1
  · intro J x y
    rfl
