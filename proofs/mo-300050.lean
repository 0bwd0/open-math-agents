import OMAStatements.S_mo_300050
import Mathlib

namespace OMA.S_mo_300050_Proof

private abbrev I01 := Set.Icc (0 : ℝ) 1
private abbrev R0 := C(I01, ℝ)

private noncomputable def c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private lemma c_pos (n : ℕ) : 0 < c n := by
  unfold c
  positivity

private lemma c_succ_lt (n : ℕ) : c (n + 1) < c n := by
  unfold c
  apply one_div_lt_one_div_of_lt
  · positivity
  · push_cast; linarith

private lemma c_anti : Antitone c := by
  refine antitone_nat_of_succ_le (fun n => (c_succ_lt n).le)

private noncomputable def ramp (a b : ℝ) : R0 where
  toFun t := min 1 (max 0 (((t : ℝ) - a) / (b - a)))
  continuous_toFun := by fun_prop

private lemma ramp_eq_zero {a b : ℝ} (hab : a < b) {t : I01} (ht : (t : ℝ) ≤ a) :
    ramp a b t = 0 := by
  change min 1 (max 0 (((t : ℝ) - a) / (b - a))) = 0
  have h1 : ((t : ℝ) - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left h1, min_eq_right (by norm_num)]

private lemma ramp_eq_one {a b : ℝ} (hab : a < b) {t : I01} (ht : b ≤ (t : ℝ)) :
    ramp a b t = 1 := by
  change min 1 (max 0 (((t : ℝ) - a) / (b - a))) = 1
  have h1 : 1 ≤ ((t : ℝ) - a) / (b - a) := by
    rw [one_le_div (by linarith)]
    linarith
  rw [max_eq_right (by linarith), min_eq_left h1]

private noncomputable def F (n : ℕ) : R0 := ramp (c (n + 1)) (c n)

private lemma F_eq_zero (n : ℕ) {t : I01} (ht : (t : ℝ) ≤ c (n + 1)) : F n t = 0 :=
  ramp_eq_zero (c_succ_lt n) ht

private lemma F_eq_one (n : ℕ) {t : I01} (ht : c n ≤ (t : ℝ)) : F n t = 1 :=
  ramp_eq_one (c_succ_lt n) ht

private noncomputable def phi : ℕ → R0
  | 0 => F 0
  | n + 1 => F (n + 1) - F n

private lemma phi_eq_zero_of_le (n : ℕ) {t : I01} (ht : (t : ℝ) ≤ c (n + 1)) :
    phi n t = 0 := by
  cases n with
  | zero => exact F_eq_zero 0 ht
  | succ m =>
    change F (m + 1) t - F m t = 0
    have h1 : F (m + 1) t = 0 := F_eq_zero (m + 1) ht
    have h2 : F m t = 0 := F_eq_zero m (ht.trans (c_succ_lt (m + 1)).le)
    rw [h1, h2, sub_self]

private lemma phi_succ_eq_zero_of_ge (n : ℕ) {t : I01} (ht : c n ≤ (t : ℝ)) :
    phi (n + 1) t = 0 := by
  change F (n + 1) t - F n t = 0
  have h1 : F (n + 1) t = 1 := F_eq_one (n + 1) ((c_succ_lt n).le.trans ht)
  have h2 : F n t = 1 := F_eq_one n ht
  rw [h1, h2, sub_self]

private lemma sum_phi_range (N : ℕ) (t : I01) :
    ∑ k ∈ Finset.range (N + 1), phi k t = F N t := by
  induction N with
  | zero => simp [phi]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    change F m t + (F (m + 1) t - F m t) = F (m + 1) t
    ring

private def I0 : Ideal R0 where
  carrier := { f : R0 | ∃ ε > (0 : ℝ), ∀ t : I01, (t : ℝ) ≤ ε → f t = 0 }
  add_mem' := by
    rintro f g ⟨ε₁, hε₁, hf⟩ ⟨ε₂, hε₂, hg⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun t ht => ?_⟩
    change f t + g t = 0
    rw [hf t (ht.trans (min_le_left _ _)), hg t (ht.trans (min_le_right _ _)), add_zero]
  zero_mem' := ⟨1, one_pos, fun _ _ => rfl⟩
  smul_mem' := by
    rintro r f ⟨ε, hε, hf⟩
    refine ⟨ε, hε, fun t ht => ?_⟩
    change r t * f t = 0
    rw [hf t ht, mul_zero]

private noncomputable def xSeq (n : ℕ) : I0 :=
  ⟨F (n + 1), c (n + 2), c_pos (n + 2), fun _ ht => F_eq_zero (n + 1) ht⟩

private lemma phi_mul_xSeq (n : ℕ) (t : I01) :
    phi n t * (xSeq n : R0) t = phi n t := by
  by_cases h : (t : ℝ) ≤ c (n + 1)
  · rw [phi_eq_zero_of_le n h, zero_mul]
  · have h' : c (n + 1) ≤ (t : ℝ) := le_of_not_ge h
    change phi n t * F (n + 1) t = phi n t
    rw [F_eq_one (n + 1) h', mul_one]

private lemma exists_bound_mul_phi (g : I0) :
    ∃ N : ℕ, c N ≤ (Classical.choose g.2) ∧ ∀ k, N + 1 ≤ k → (g : R0) * phi k = 0 := by
  set ε := Classical.choose g.2
  have hε : ε > 0 ∧ ∀ t : I01, (t : ℝ) ≤ ε → (g : R0) t = 0 := Classical.choose_spec g.2
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε.1
  refine ⟨N, hN.le, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm : N ≤ m := by omega
  ext t
  change (g : R0) t * phi (m + 1) t = 0
  by_cases ht : (t : ℝ) ≤ ε
  · rw [hε.2 t ht, zero_mul]
  · have ht' : c m ≤ (t : ℝ) := (c_anti hm).trans (hN.le.trans (le_of_not_ge ht))
    rw [phi_succ_eq_zero_of_ge m ht', mul_zero]

private lemma support_mul_phi_finite (g : I0) :
    (Function.support (fun n : ℕ => (g : R0) * phi n)).Finite := by
  obtain ⟨N, -, hN⟩ := exists_bound_mul_phi g
  refine (Finset.range (N + 1)).finite_toSet.subset (fun k hk => ?_)
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hlt
  have hge : N + 1 ≤ k := by omega
  exact hk (hN k hge)

private noncomputable def splitMap : I0 →ₗ[R0] (ℕ →₀ R0) where
  toFun g := Finsupp.ofSupportFinite (fun n => (g : R0) * phi n) (support_mul_phi_finite g)
  map_add' g₁ g₂ := by
    ext n
    simp [Finsupp.ofSupportFinite_coe, add_mul]
  map_smul' r g := by
    ext n
    simp [Finsupp.ofSupportFinite_coe, mul_assoc]

private lemma projective_I0 : Module.Projective R0 I0 := by
  refine Module.Projective.of_split splitMap (Finsupp.linearCombination R0 xSeq) ?_
  ext g : 1
  apply Subtype.ext
  ext t
  obtain ⟨N, hNc, hNzero⟩ := exists_bound_mul_phi g
  have hsub : (splitMap g).support ⊆ Finset.range (N + 1) := by
    intro k hk
    rw [Finsupp.mem_support_iff] at hk
    simp only [Finset.mem_range]
    by_contra hlt
    have hge : N + 1 ≤ k := by omega
    have hval : splitMap g k = (g : R0) * phi k := by
      simp [splitMap, Finsupp.ofSupportFinite_coe]
    rw [hval] at hk
    exact hk (hNzero k hge)
  have hlin : (Finsupp.linearCombination R0 xSeq) (splitMap g) =
      ∑ k ∈ Finset.range (N + 1), (splitMap g k) • xSeq k := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_subset hsub (fun k _ hk => ?_)
    rw [Finsupp.notMem_support_iff.mp hk, zero_smul]
  change ((Finsupp.linearCombination R0 xSeq (splitMap g) : I0) : R0) t = (g : R0) t
  rw [hlin]
  have heval : ((∑ k ∈ Finset.range (N + 1), splitMap g k • xSeq k : I0) : R0) t =
      ∑ k ∈ Finset.range (N + 1), (g : R0) t * (phi k t * (xSeq k : R0) t) := by
    rw [Submodule.coe_sum, ContinuousMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hval : splitMap g k = (g : R0) * phi k := by
      simp [splitMap, Finsupp.ofSupportFinite_coe]
    change (splitMap g k * (xSeq k : R0)) t = (g : R0) t * (phi k t * (xSeq k : R0) t)
    rw [hval]
    change ((g : R0) t * phi k t) * (xSeq k : R0) t = (g : R0) t * (phi k t * (xSeq k : R0) t)
    ring
  rw [heval]
  simp_rw [phi_mul_xSeq]
  rw [← Finset.mul_sum, sum_phi_range]
  set ε := Classical.choose g.2
  have hε : ε > 0 ∧ ∀ u : I01, (u : ℝ) ≤ ε → (g : R0) u = 0 := Classical.choose_spec g.2
  by_cases ht : (t : ℝ) ≤ ε
  · rw [hε.2 t ht, zero_mul]
  · have ht' : c N ≤ (t : ℝ) := hNc.trans (le_of_not_ge ht)
    rw [F_eq_one N ht', mul_one]

private lemma idempotent_eq_zero_or_one (t : R0) (ht : t * t = t) : t = 0 ∨ t = 1 := by
  have hval : ∀ u : I01, t u = 0 ∨ t u = 1 := by
    intro u
    have h : t u * t u = t u := congrArg (fun f : R0 => f u) ht
    have h' : t u * (t u - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h' with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have : PreconnectedSpace I01 := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  by_cases h0 : ∃ u : I01, t u = 0
  · left
    ext u
    rcases hval u with hu | hu
    · exact hu
    · exfalso
      obtain ⟨v, hv⟩ := h0
      have hmem : (1 / 2 : ℝ) ∈ Set.Icc (t v) (t u) := by
        rw [hv, hu]; constructor <;> norm_num
      obtain ⟨w, hw⟩ := intermediate_value_univ v u t.continuous hmem
      rcases hval w with hw0 | hw1 <;> linarith
  · right
    push Not at h0
    ext u
    exact (hval u).resolve_left (h0 u)

private lemma exists_common_eps (S : Finset I0) :
    ∃ ε > (0 : ℝ), ∀ s ∈ S, ∀ u : I01, (u : ℝ) ≤ ε → (s : R0) u = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun _ hs => False.elim (Finset.notMem_empty _ hs)⟩
  | @insert a S _ ih =>
    obtain ⟨ε₁, hε₁, ha⟩ := a.2
    obtain ⟨ε₂, hε₂, hS⟩ := ih
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s hs u hu => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact ha u (hu.trans (min_le_left _ _))
    · exact hS s hs' u (hu.trans (min_le_right _ _))

end OMA.S_mo_300050_Proof

open OMA.S_mo_300050_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300050.main) := by
  intro hmain
  have : Module.Projective R0 I0 := projective_I0
  let x₀ : I0 := xSeq 0
  let M : Submodule R0 I0 := Submodule.span R0 {x₀}
  have hM_fg : M.FG := Submodule.fg_span_singleton x₀
  obtain ⟨P', hMP', hP'_fg, hP'_proj⟩ := hmain R0 I0 M hM_fg
  have : Module.Projective R0 P' := hP'_proj
  obtain ⟨S, hS⟩ := hP'_fg
  let v : S → P' := fun s => ⟨s.1, hS ▸ Submodule.subset_span s.2⟩
  let π : (S → R0) →ₗ[R0] P' :=
    { toFun := fun f => ∑ s : S, f s • v s
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [mul_smul, Finset.smul_sum] }
  have hπ_surj : Function.Surjective π := by
    intro y
    have hy : y.1 ∈ Submodule.span R0 (S : Set I0) := hS.symm ▸ y.2
    rw [Submodule.mem_span_finset] at hy
    obtain ⟨f, -, hf⟩ := hy
    refine ⟨fun s => f s.1, Subtype.ext ?_⟩
    change ((∑ s : S, f s.1 • v s : P') : I0) = y.1
    rw [Submodule.coe_sum]
    simp only [SetLike.val_smul, v]
    rw [Finset.univ_eq_attach, Finset.sum_attach S (fun a => f a • a)]
    exact hf
  obtain ⟨ι, hι⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hπ_ι : ∀ y : P', ∑ s : S, ι y s • v s = y := fun y =>
    LinearMap.congr_fun hι y
  have hcomm : ∀ (y z : P') (s : S),
      ((y : I0) : R0) * ι z s = ((z : I0) : R0) * ι y s := by
    intro y z s
    have hsmul : ((y : I0) : R0) • z = ((z : I0) : R0) • y := by
      apply Subtype.ext
      apply Subtype.ext
      exact mul_comm ((y : I0) : R0) ((z : I0) : R0)
    have h1 := congrArg (fun w : P' => ι w s) hsmul
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using h1
  let t : R0 := ∑ s : S, ι (v s) s
  have ht_mul : ∀ y : P', t * ((y : I0) : R0) = ((y : I0) : R0) := by
    intro y
    calc
      t * ((y : I0) : R0)
          = ∑ s : S, ι (v s) s * ((y : I0) : R0) := Finset.sum_mul _ _ _
      _ = ∑ s : S, ((y : I0) : R0) * ι (v s) s := by
            refine Finset.sum_congr rfl (fun s _ => mul_comm _ _)
      _ = ∑ s : S, ((v s : I0) : R0) * ι y s := by
            refine Finset.sum_congr rfl (fun s _ => hcomm y (v s) s)
      _ = ∑ s : S, ι y s * ((v s : I0) : R0) := by
            refine Finset.sum_congr rfl (fun s _ => mul_comm _ _)
      _ = (((∑ s : S, ι y s • v s : P') : I0) : R0) := by
            simp
      _ = ((y : I0) : R0) := by rw [hπ_ι y]
  have ht_smul : ∀ y : P', t • y = y := by
    intro y
    apply Subtype.ext
    apply Subtype.ext
    exact ht_mul y
  have ht_idem : t * t = t := by
    calc
      t * t = ∑ s : S, t * ι (v s) s := Finset.mul_sum _ _ _
      _ = ∑ s : S, ι (t • v s) s := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      _ = ∑ s : S, ι (v s) s := by
            refine Finset.sum_congr rfl (fun s _ => by rw [ht_smul])
      _ = t := rfl
  obtain ⟨ε, hε, hSε⟩ := exists_common_eps S
  let h : R0 :=
    { toFun := fun u => max 0 (ε - (u : ℝ))
      continuous_toFun := by fun_prop }
  have hh_ne : h ≠ 0 := by
    intro hh0
    have h0 : h ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 :=
      congrArg (fun f : R0 => f ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) hh0
    change max 0 (ε - 0) = 0 at h0
    rw [sub_zero, max_eq_right hε.le] at h0
    linarith
  have hh_smul : ∀ s : S, h • v s = 0 := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    ext u
    change max 0 (ε - (u : ℝ)) * (s.1 : R0) u = 0
    by_cases hu : (u : ℝ) ≤ ε
    · rw [hSε s.1 s.2 u hu, mul_zero]
    · have hu' : ε - (u : ℝ) ≤ 0 := by linarith
      rw [max_eq_left hu', zero_mul]
  have hht : h * t = 0 := by
    calc
      h * t = ∑ s : S, h * ι (v s) s := Finset.mul_sum _ _ _
      _ = ∑ s : S, ι (h • v s) s := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      _ = ∑ s : S, ι 0 s := by
            refine Finset.sum_congr rfl (fun s _ => by rw [hh_smul])
      _ = 0 := by simp
  have ht_zero : t = 0 := by
    rcases idempotent_eq_zero_or_one t ht_idem with h0 | h1
    · exact h0
    · exfalso
      rw [h1, mul_one] at hht
      exact hh_ne hht
  let y₀ : P' := ⟨x₀, hMP' (Submodule.subset_span rfl)⟩
  have hy₀ : ((y₀ : I0) : R0) = 0 := by
    have := ht_mul y₀
    rw [ht_zero, zero_mul] at this
    exact this.symm
  have h1 : ((y₀ : I0) : R0) ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 :=
    congrArg (fun f : R0 => f ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩) hy₀
  have h2 : ((y₀ : I0) : R0) ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 1 :=
    F_eq_one 1 (by unfold c; norm_num)
  linarith
