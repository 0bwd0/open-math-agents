import OMAStatements.S_mo_389324

open OMA.S_mo_389324
open scoped RealInnerProductSpace NNReal
open Set

namespace OMA.P_mo_389324

private lemma mem_span_nnreal_finset_iff {n : ℕ} {S : Finset (Space n)} {x : Space n} :
    x ∈ Submodule.span ℝ≥0 (S : Set (Space n)) ↔
      ∃ c : Space n → ℝ, (∀ v ∈ S, 0 ≤ c v) ∧ ∑ v ∈ S, c v • v = x := by
  classical
  constructor
  · intro hx
    refine Submodule.span_induction (p := fun y _ =>
      ∃ c : Space n → ℝ, (∀ v ∈ S, 0 ≤ c v) ∧ ∑ v ∈ S, c v • v = y) ?_ ?_ ?_ ?_ hx
    · intro v hv
      have hvS : v ∈ S := Finset.mem_coe.mp hv
      refine ⟨fun w => if w = v then 1 else 0, fun w _ => by dsimp; split_ifs <;> norm_num, ?_⟩
      simp [Finset.sum_ite_eq', hvS]
    · exact ⟨fun _ => 0, fun _ _ => le_rfl, by simp⟩
    · rintro y z _ _ ⟨cy, hcy, rfl⟩ ⟨cz, hcz, rfl⟩
      refine ⟨fun v => cy v + cz v, fun v hv => add_nonneg (hcy v hv) (hcz v hv), ?_⟩
      simp [add_smul, Finset.sum_add_distrib]
    · rintro r y _ ⟨cy, hcy, rfl⟩
      refine ⟨fun v => (r : ℝ) * cy v, fun v hv => mul_nonneg r.2 (hcy v hv), ?_⟩
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      change ((r : ℝ) * cy v) • v = (r : ℝ) • (cy v • v)
      rw [mul_smul]
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun v hv => ?_
    have hmem : v ∈ Submodule.span ℝ≥0 (S : Set (Space n)) := Submodule.subset_span hv
    exact Submodule.smul_mem _ (⟨c v, hc v hv⟩ : ℝ≥0) hmem

private lemma exists_linearIndepOn_of_mem_span_nnreal {n : ℕ} :
    ∀ (k : ℕ) (T : Finset (Space n)), T.card = k → ∀ {x : Space n},
      x ∈ Submodule.span ℝ≥0 (T : Set (Space n)) →
      ∃ T' ⊆ T, LinearIndepOn ℝ id (T' : Set (Space n)) ∧
        x ∈ Submodule.span ℝ≥0 (T' : Set (Space n)) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T hcard x hx
    by_cases hli : LinearIndepOn ℝ id (T : Set (Space n))
    · exact ⟨T, Finset.Subset.refl T, hli, hx⟩
    · obtain ⟨c, hc, hsum⟩ := mem_span_nnreal_finset_iff.mp hx
      by_cases hzero : ∃ v ∈ T, c v = 0
      · obtain ⟨v, hvT, hcv⟩ := hzero
        have hx' : x ∈ Submodule.span ℝ≥0 ((T.erase v : Finset (Space n)) : Set (Space n)) := by
          refine mem_span_nnreal_finset_iff.mpr ⟨c, fun w hw => hc w (Finset.mem_of_mem_erase hw), ?_⟩
          rw [← hsum]
          symm
          exact Finset.sum_erase_eq_sub hvT |> fun h => by rw [h, hcv, zero_smul, sub_zero]
        have hlt : (T.erase v).card < k := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hvT
        obtain ⟨T', hT'sub, hT'li, hT'x⟩ := ih _ hlt (T.erase v) rfl hx'
        exact ⟨T', hT'sub.trans (Finset.erase_subset v T), hT'li, hT'x⟩
      · push Not at hzero
        have hcpos : ∀ v ∈ T, 0 < c v := fun v hv => lt_of_le_of_ne (hc v hv) (Ne.symm (hzero v hv))
        have hnotli : ¬ LinearIndependent ℝ (fun v : T => (v : Space n)) := hli
        rw [Fintype.not_linearIndependent_iff] at hnotli
        obtain ⟨g, hgsum, ⟨v₀, hv₀⟩⟩ := hnotli
        let d0 : Space n → ℝ := fun v => if hv : v ∈ T then g ⟨v, hv⟩ else 0
        have hd0sum : ∑ v ∈ T, d0 v • v = 0 := by
          have : ∑ v ∈ T, d0 v • v = ∑ v : T, g v • (v : Space n) := by
            rw [← Finset.sum_attach (s := T)]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp [d0, v.2]
          rw [this, hgsum]
        have hd : ∃ d : Space n → ℝ, (∑ v ∈ T, d v • v = 0) ∧ ∃ v ∈ T, 0 < d v := by
          rcases lt_or_gt_of_ne hv₀ with hlt | hgt
          · refine ⟨fun v => -d0 v, ?_, v₀.1, v₀.2, ?_⟩
            · simp [neg_smul, Finset.sum_neg_distrib, hd0sum]
            · simp [d0, v₀.2, hlt]
          · exact ⟨d0, hd0sum, v₀.1, v₀.2, by simp [d0, v₀.2, hgt]⟩
        obtain ⟨d, hdsum, vpos, hvposT, hdpos⟩ := hd
        let Tpos := T.filter (fun v => 0 < d v)
        have hTpos : Tpos.Nonempty := ⟨vpos, Finset.mem_filter.mpr ⟨hvposT, hdpos⟩⟩
        obtain ⟨v₁, hv₁Tpos, hv₁min⟩ := Finset.exists_min_image Tpos (fun v => c v / d v) hTpos
        have hv₁T : v₁ ∈ T := (Finset.mem_filter.mp hv₁Tpos).1
        have hdv₁ : 0 < d v₁ := (Finset.mem_filter.mp hv₁Tpos).2
        let t : ℝ := c v₁ / d v₁
        have htpos : 0 < t := div_pos (hcpos v₁ hv₁T) hdv₁
        let c' : Space n → ℝ := fun v => c v - t * d v
        have hc'nonneg : ∀ v ∈ T, 0 ≤ c' v := by
          intro v hv
          dsimp [c']
          by_cases hdv : 0 < d v
          · have hle : t ≤ c v / d v := hv₁min v (Finset.mem_filter.mpr ⟨hv, hdv⟩)
            have hmul : t * d v ≤ c v := (le_div_iff₀ hdv).mp hle
            linarith
          · push Not at hdv
            have : t * d v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le hdv
            linarith [hc v hv]
        have hc'v₁ : c' v₁ = 0 := by
          dsimp [c', t]
          field_simp [hdv₁.ne']
          ring
        have hc'sum : ∑ v ∈ T.erase v₁, c' v • v = x := by
          have h1 : ∑ v ∈ T.erase v₁, c' v • v = ∑ v ∈ T, c' v • v := by
            rw [Finset.sum_erase_eq_sub hv₁T, hc'v₁, zero_smul, sub_zero]
          rw [h1]
          calc ∑ v ∈ T, c' v • v
              = ∑ v ∈ T, (c v • v - t • (d v • v)) := by
                refine Finset.sum_congr rfl fun v _ => ?_
                dsimp [c']
                rw [sub_smul, mul_smul]
            _ = (∑ v ∈ T, c v • v) - t • (∑ v ∈ T, d v • v) := by
                rw [Finset.sum_sub_distrib, Finset.smul_sum]
            _ = x := by rw [hsum, hdsum, smul_zero, sub_zero]
        have hx' : x ∈ Submodule.span ℝ≥0 ((T.erase v₁ : Finset (Space n)) : Set (Space n)) :=
          mem_span_nnreal_finset_iff.mpr
            ⟨c', fun w hw => hc'nonneg w (Finset.mem_of_mem_erase hw), hc'sum⟩
        have hlt : (T.erase v₁).card < k := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hv₁T
        obtain ⟨T', hT'sub, hT'li, hT'x⟩ := ih _ hlt (T.erase v₁) rfl hx'
        exact ⟨T', hT'sub.trans (Finset.erase_subset v₁ T), hT'li, hT'x⟩

private lemma isClosed_span_nnreal_of_linearIndepOn {n : ℕ} (T : Finset (Space n))
    (hli : LinearIndepOn ℝ id (T : Set (Space n))) :
    IsClosed (Submodule.span ℝ≥0 (T : Set (Space n)) : Set (Space n)) := by
  classical
  have hli' : LinearIndependent ℝ (fun v : T => (v : Space n)) := hli
  let V : Submodule ℝ (Space n) := Submodule.span ℝ (Set.range (fun v : T => (v : Space n)))
  let b : Module.Basis T ℝ V := Module.Basis.span hli'
  have hVclosed : IsClosed (V : Set (Space n)) := Submodule.closed_of_finiteDimensional V
  let W : Set V := {y : V | ∀ i : T, 0 ≤ b.coord i y}
  have hWclosed : IsClosed W := by
    have : W = ⋂ i : T, (b.coord i) ⁻¹' Set.Ici (0 : ℝ) := by
      ext y; simp [W]
    rw [this]
    refine isClosed_iInter fun i => isClosed_Ici.preimage ?_
    exact LinearMap.continuous_of_finiteDimensional (b.coord i)
  have hImgClosed : IsClosed ((Subtype.val : V → Space n) '' W) :=
    hVclosed.isClosedMap_subtype_val W hWclosed
  have hbval : ∀ i : T, ((b i : V) : Space n) = (i : Space n) := fun i =>
    Module.Basis.coe_span_apply hli' i
  have hEq : ((Subtype.val : V → Space n) '' W) =
      (Submodule.span ℝ≥0 (T : Set (Space n)) : Set (Space n)) := by
    ext x
    constructor
    · rintro ⟨y, hyW, rfl⟩
      have hyrepr : ∑ i : T, b.coord i y • b i = y := by
        simpa [Module.Basis.coord_apply] using b.sum_repr y
      have hval : ∑ i : T, b.coord i y • (i : Space n) = (y : Space n) := by
        have h := congrArg (Subtype.val : V → Space n) hyrepr
        simpa [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hbval] using h
      refine mem_span_nnreal_finset_iff.mpr ?_
      refine ⟨fun v => if hv : v ∈ T then b.coord ⟨v, hv⟩ y else 0, fun v hv => ?_, ?_⟩
      · simp only [hv, ↓reduceDIte]
        exact hyW ⟨v, hv⟩
      · rw [← hval, ← Finset.sum_attach (s := T)]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp [v.2]
    · intro hx
      obtain ⟨c, hc, hsum⟩ := mem_span_nnreal_finset_iff.mp hx
      have hxV : x ∈ V := by
        rw [← hsum]
        refine Submodule.sum_mem V fun v hv =>
          Submodule.smul_mem V _ (Submodule.subset_span ⟨⟨v, hv⟩, rfl⟩)
      refine ⟨⟨x, hxV⟩, ?_, rfl⟩
      intro i
      have hlin : (⟨x, hxV⟩ : V) = ∑ j : T, c j.1 • b j := by
        apply Subtype.ext
        change x = ↑(∑ j : T, c j.1 • b j)
        rw [← hsum]
        simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hbval]
        rw [← Finset.sum_attach (s := T)]
        rfl
      have hcoeff : b.coord i ⟨x, hxV⟩ = c i.1 := by
        rw [hlin, map_sum]
        simp [Module.Basis.coord_apply, Finsupp.single_apply]
      rw [hcoeff]
      exact hc i.1 i.2
  rw [← hEq]
  exact hImgClosed

private lemma isClosed_span_nnreal_finset {n : ℕ} (S : Finset (Space n)) :
    IsClosed (Submodule.span ℝ≥0 (S : Set (Space n)) : Set (Space n)) := by
  classical
  let F : Finset (Finset (Space n)) :=
    S.powerset.filter (fun T => LinearIndepOn ℝ id (T : Set (Space n)))
  have hEq : (Submodule.span ℝ≥0 (S : Set (Space n)) : Set (Space n)) =
      ⋃ T ∈ (F : Set (Finset (Space n))), (Submodule.span ℝ≥0 (T : Set (Space n)) : Set (Space n)) := by
    ext x
    simp only [SetLike.mem_coe, mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨T, hTsub, hTli, hTx⟩ := exists_linearIndepOn_of_mem_span_nnreal S.card S rfl hx
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, hTli⟩, hTx⟩
    · rintro ⟨T, hTF, hTx⟩
      have hTsub : (T : Set (Space n)) ⊆ (S : Set (Space n)) :=
        Finset.coe_subset.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp hTF).1)
      exact Submodule.span_mono hTsub hTx
  rw [hEq]
  refine F.finite_toSet.isClosed_biUnion fun T hTF => ?_
  exact isClosed_span_nnreal_of_linearIndepOn T (Finset.mem_filter.mp hTF).2

private lemma farkas_finset {n : ℕ} (S : Finset (Space n)) {v : Space n}
    (hv : v ∉ Submodule.span ℝ≥0 (S : Set (Space n))) :
    ∃ d : Space n, (∀ w ∈ S, 0 ≤ ⟪d, w⟫) ∧ ⟪d, v⟫ < 0 := by
  let C : ProperCone ℝ (Space n) :=
    { carrier := (Submodule.span ℝ≥0 (S : Set (Space n)) : Set (Space n))
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun c _ hx => Submodule.smul_mem _ (⟨c.1, c.2⟩ : ℝ≥0) hx
      isClosed' := isClosed_span_nnreal_finset S }
  have hvC : v ∉ C := hv
  obtain ⟨d, hdC, hdv⟩ := C.hyperplane_separation' hvC
  refine ⟨d, fun w hw => ?_, ?_⟩
  · rw [real_inner_comm]
    exact hdC w (Submodule.subset_span hw)
  · rw [real_inner_comm]
    exact hdv

private lemma convex_polytope {n m : ℕ} (u : Fin m → Space n) (a : Fin m → ℝ) :
    Convex ℝ (polytope u a) := by
  intro x hx y hy c₁ c₂ hc₁ hc₂ hsum i
  have h1 : -a i ≤ ⟪x, u i⟫ := hx i
  have h2 : -a i ≤ ⟪y, u i⟫ := hy i
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hm1 : c₁ * (-a i) ≤ c₁ * ⟪x, u i⟫ := mul_le_mul_of_nonneg_left h1 hc₁
  have hm2 : c₂ * (-a i) ≤ c₂ * ⟪y, u i⟫ := mul_le_mul_of_nonneg_left h2 hc₂
  have hadd : (c₁ + c₂) * (-a i) = -a i := by rw [hsum, one_mul]
  linarith

private lemma convex_face {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ} {Q : Set (Space n)}
    (hQ : IsFace (polytope u a) Q) : Convex ℝ Q := by
  rcases hQ with rfl | ⟨w, b, _, rfl⟩
  · exact convex_empty
  · intro x hx y hy c₁ c₂ hc₁ hc₂ hsum
    refine ⟨convex_polytope u a hx.1 hy.1 hc₁ hc₂ hsum, ?_⟩
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial, hx.2, hy.2]
    calc c₁ * b + c₂ * b = (c₁ + c₂) * b := by ring
      _ = b := by rw [hsum, one_mul]

private lemma face_subset_polytope {n m : ℕ} {u : Fin m → Space n} {a : Fin m → ℝ}
    {Q : Set (Space n)} (hQ : IsFace (polytope u a) Q) : Q ⊆ polytope u a := by
  rcases hQ with rfl | ⟨w, b, _, rfl⟩
  · exact empty_subset _
  · exact fun _ hx => hx.1

end OMA.P_mo_389324

theorem OMA.solution : type_of% @OMA.S_mo_389324.main := by
  classical
  intro n m u a h_int h_bdd _ _ Q hQ
  let I : Finset (Fin m) := Finset.univ.filter (fun i => Q ⊆ facetSet u a i)
  let S : Finset (Space n) := I.image u
  have hS : (S : Set (Space n)) = activeNormals u a Q := by
    ext v
    simp [S, I, activeNormals, eq_comm]
  rw [← hS]
  ext v
  simp only [SetLike.mem_coe, mem_ofPred_eq]
  constructor
  · intro hv
    refine Submodule.span_induction (p := fun w _ =>
      ∀ x ∈ Q, ∀ y ∈ polytope u a, ⟪x, w⟫ ≤ ⟪y, w⟫) ?_ ?_ ?_ ?_ hv
    · intro w hw x hx y hy
      rw [hS] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      have hx' : ⟪x, u i⟫ = -a i := (hi hx).2
      have hy' : -a i ≤ ⟪y, u i⟫ := hy i
      linarith
    · intro x _ y _
      simp
    · intro w₁ w₂ _ _ ih₁ ih₂ x hx y hy
      rw [inner_add_right, inner_add_right]
      exact add_le_add (ih₁ x hx y hy) (ih₂ x hx y hy)
    · intro c w _ ih x hx y hy
      change ⟪x, (c : ℝ) • w⟫ ≤ ⟪y, (c : ℝ) • w⟫
      rw [inner_smul_right, inner_smul_right]
      exact mul_le_mul_of_nonneg_left (ih x hx y hy) c.2
  · intro hv
    by_contra hvnot
    obtain ⟨d, hdS, hdv⟩ := OMA.P_mo_389324.farkas_finset S hvnot
    have hdI : ∀ i ∈ I, 0 ≤ ⟪d, u i⟫ := fun i hi =>
      hdS (u i) (Finset.mem_image_of_mem u hi)
    rcases Q.eq_empty_or_nonempty with rfl | hQne
    · have hdall : ∀ i : Fin m, 0 ≤ ⟪d, u i⟫ := fun i =>
        hdI i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, empty_subset _⟩)
      have hdne : d ≠ 0 := by
        intro h0
        rw [h0, inner_zero_left] at hdv
        exact lt_irrefl 0 hdv
      have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hdne
      obtain ⟨x₀, hx₀⟩ := h_int.mono interior_subset
      obtain ⟨C, hC⟩ := h_bdd.subset_closedBall (0 : Space n)
      let t : ℝ := (max C 0 + ‖x₀‖ + 1) / ‖d‖
      have htpos : 0 < t := div_pos (by positivity) hdnorm
      have hy : x₀ + t • d ∈ polytope u a := by
        intro i
        rw [inner_add_left, inner_smul_left]
        simp only [conj_trivial]
        have h1 : -a i ≤ ⟪x₀, u i⟫ := hx₀ i
        have h2 : 0 ≤ t * ⟪d, u i⟫ := mul_nonneg htpos.le (hdall i)
        linarith
      have hnorm_le : ‖x₀ + t • d‖ ≤ C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC hy
      have htri : ‖t • d‖ - ‖x₀‖ ≤ ‖x₀ + t • d‖ := by
        have h1 : ‖(x₀ + t • d) - x₀‖ ≤ ‖x₀ + t • d‖ + ‖x₀‖ := norm_sub_le (x₀ + t • d) x₀
        rw [add_sub_cancel_left] at h1
        linarith
      have htd : ‖t • d‖ = max C 0 + ‖x₀‖ + 1 := by
        rw [norm_smul, Real.norm_of_nonneg htpos.le]
        dsimp [t]
        field_simp [hdnorm.ne']
      have : max C 0 + 1 ≤ C := by linarith
      linarith [le_max_left C 0]
    · have hQsub : Q ⊆ polytope u a := OMA.P_mo_389324.face_subset_polytope hQ
      have hQconv : Convex ℝ Q := OMA.P_mo_389324.convex_face hQ
      let J : Finset (Fin m) := Finset.univ.filter (fun j => ¬ Q ⊆ facetSet u a j)
      have hx₀_ex : ∃ x₀ ∈ Q, ∀ j ∈ J, -a j < ⟪x₀, u j⟫ := by
        by_cases hJ : J.Nonempty
        · have hpick : ∀ j : Fin m, j ∈ J → ∃ x ∈ Q, -a j < ⟪x, u j⟫ := by
            intro j hj
            have hnot : ¬ Q ⊆ facetSet u a j := (Finset.mem_filter.mp hj).2
            rw [Set.not_subset] at hnot
            obtain ⟨x, hxQ, hxn⟩ := hnot
            have hxP : x ∈ polytope u a := hQsub hxQ
            have hge : -a j ≤ ⟪x, u j⟫ := hxP j
            have hne : ⟪x, u j⟫ ≠ -a j := fun heq => hxn ⟨hxP, heq⟩
            exact ⟨x, hxQ, lt_of_le_of_ne hge (Ne.symm hne)⟩
          choose x hxQ hstrict using hpick
          let f : Fin m → Space n := fun j => if hj : j ∈ J then x j hj else hQne.some
          let x₀ : Space n := J.centerMass (fun _ => (1 : ℝ)) f
          have hcardpos : (0 : ℝ) < (J.card : ℝ) := Nat.cast_pos.mpr hJ.card_pos
          have hx₀Q : x₀ ∈ Q := by
            refine hQconv.centerMass_mem (fun _ _ => by norm_num) ?_ ?_
            · simpa using hcardpos
            · intro j hj
              simp [f, hj, hxQ j hj]
          refine ⟨x₀, hx₀Q, fun k hk => ?_⟩
          have hinner : ⟪x₀, u k⟫ = (J.card : ℝ)⁻¹ * ∑ j ∈ J, ⟪f j, u k⟫ := by
            simp [x₀, Finset.centerMass, inner_smul_left, sum_inner]
          rw [hinner]
          have hsum_gt : ∑ j ∈ J, (-a k) < ∑ j ∈ J, ⟪f j, u k⟫ := by
            refine Finset.sum_lt_sum ?_ ⟨k, hk, ?_⟩
            · intro j hj
              have hfj : f j ∈ Q := by simp [f, hj, hxQ j hj]
              exact hQsub hfj k
            · simp [f, hk, hstrict k hk]
          simp only [Finset.sum_const, nsmul_eq_mul] at hsum_gt
          rw [lt_inv_mul_iff₀ hcardpos]
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hJ
          obtain ⟨x₀, hx₀Q⟩ := hQne
          exact ⟨x₀, hx₀Q, fun j hj => by simp [hJ] at hj⟩
      obtain ⟨x₀, hx₀Q, hx₀strict⟩ := hx₀_ex
      have ht_ex : ∃ t : ℝ, 0 < t ∧ ∀ j ∈ J, -a j ≤ ⟪x₀ + t • d, u j⟫ := by
        by_cases hJ : J.Nonempty
        · let g : Fin m → ℝ := fun j => (⟪x₀, u j⟫ + a j) / (|⟪d, u j⟫| + 1)
          obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image J g hJ
          have htpos : 0 < g j₀ := by
            refine div_pos ?_ (by positivity)
            linarith [hx₀strict j₀ hj₀]
          refine ⟨g j₀, htpos, fun j hj => ?_⟩
          have hle : g j₀ ≤ g j := hmin j hj
          have hden : 0 < |⟪d, u j⟫| + 1 := by positivity
          have hmul : g j₀ * (|⟪d, u j⟫| + 1) ≤ ⟪x₀, u j⟫ + a j := (le_div_iff₀ hden).mp hle
          have h1 : g j₀ * |⟪d, u j⟫| ≤ g j₀ * (|⟪d, u j⟫| + 1) := by nlinarith
          have h2 : -|⟪d, u j⟫| ≤ ⟪d, u j⟫ := neg_abs_le _
          rw [inner_add_left, inner_smul_left]
          simp only [conj_trivial]
          nlinarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hJ
          exact ⟨1, zero_lt_one, fun j hj => by simp [hJ] at hj⟩
      obtain ⟨t, htpos, htJ⟩ := ht_ex
      have hyP : x₀ + t • d ∈ polytope u a := by
        intro i
        by_cases hi : i ∈ I
        · have hsub : Q ⊆ facetSet u a i := (Finset.mem_filter.mp hi).2
          have hxi : ⟪x₀, u i⟫ = -a i := (hsub hx₀Q).2
          rw [inner_add_left, inner_smul_left]
          simp only [conj_trivial, hxi]
          have hdi : 0 ≤ ⟪d, u i⟫ := hdI i hi
          nlinarith
        · have hj : i ∈ J := by
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          exact htJ i hj
      have hle := hv x₀ hx₀Q (x₀ + t • d) hyP
      rw [inner_add_left, inner_smul_left] at hle
      simp only [conj_trivial] at hle
      have hneg : t * ⟪d, v⟫ < 0 := mul_neg_of_pos_of_neg htpos hdv
      linarith
