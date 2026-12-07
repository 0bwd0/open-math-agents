import OMAStatements.S_mo_438376

open OMA.S_mo_438376

namespace OMA.P_mo_438376

open CategoryTheory

theorem lm_mk {R : Type} [CommRing R] (I : Ideal R) (S : Submonoid R) {m n : ℕ} (h : n ≤ m)
    {M N : ModuleCat R} (f : M ⟶ N) (q : Truncation I m M) (s : S) :
    localizedMap I S h f (LocalizedModule.mk q s) =
      LocalizedModule.mk (truncationMap I h f q) s := by
  unfold localizedMap
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.map_mk', ← IsLocalizedModule.mk_eq_mk']

theorem mk_zero_iff {R : Type} [CommRing R] (S : Submonoid R) {M : Type*} [AddCommGroup M]
    [Module R M] (m : M) (s : S) :
    LocalizedModule.mk m s = 0 ↔ ∃ t ∈ S, t • m = 0 := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_zero']
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, t.2, ht⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨t, ht⟩, h⟩

theorem key {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (S : Submonoid R) (n : ℕ)
    {L : Type*} [AddCommGroup L] [Module R L] [Module.Finite R L]
    (hIL : ∀ r ∈ I ^ n, ∀ x : L, r • x = 0)
    {B : Type*} [Nonempty B] (X : B → Set L)
    (hdir : ∀ b1 b2, ∃ b3, X b3 ⊆ X b1 ∧ X b3 ⊆ X b2)
    (hyp : ∀ (P : Ideal R) [P.IsPrime], I ≤ P → Disjoint (P : Set R) (S : Set R) →
      ∀ k : ℕ, ∃ b, ∀ x ∈ X b, ∃ t, t ∉ P ∧ t • x ∈ (P ^ k • ⊤ : Submodule R L)) :
    ∃ b, ∀ x ∈ X b, ∃ s ∈ S, s • x = 0 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Submodule R L, ∀ x, x ∈ T ↔ ∃ s ∈ S, s • x = 0 :=
    ⟨{ carrier := {x | ∃ s ∈ S, s • x = 0}
       zero_mem' := ⟨1, S.one_mem, smul_zero _⟩
       add_mem' := by
         rintro x y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩
         refine ⟨s * t, S.mul_mem hs ht, ?_⟩
         have h1 : (s * t) • x = 0 := by rw [mul_comm, mul_smul, hx, smul_zero]
         have h2 : (s * t) • y = 0 := by rw [mul_smul, hy, smul_zero]
         rw [smul_add, h1, h2, add_zero]
       smul_mem' := by
         rintro c x ⟨s, hs, hx⟩
         exact ⟨s, hs, by rw [smul_comm, hx, smul_zero]⟩ }, fun _ => Iff.rfl⟩
  let a : B → Ideal R := fun b => T.colon (X b)
  obtain ⟨_, ⟨b0, rfl⟩, hmax⟩ := wellFounded_gt.has_min (Set.range a) (Set.range_nonempty a)
  have hle : ∀ b, a b ≤ a b0 := by
    intro b
    obtain ⟨b3, h1, h2⟩ := hdir b b0
    have e1 : a b ≤ a b3 := Submodule.colon_mono le_rfl h1
    have e2 : a b0 ≤ a b3 := Submodule.colon_mono le_rfl h2
    have e3 : a b0 = a b3 := eq_of_le_of_not_lt e2 (hmax _ ⟨b3, rfl⟩)
    rw [e3]
    exact e1
  by_cases htop : a b0 = ⊤
  · refine ⟨b0, fun x hx => (hT x).mp ?_⟩
    have h1 : (1 : R) ∈ T.colon (X b0) := by
      show (1 : R) ∈ a b0
      rw [htop]
      exact Submodule.mem_top
    have h2 := Submodule.mem_colon.mp h1 x hx
    rwa [one_smul] at h2
  exfalso
  have : Nontrivial (R ⧸ a b0) := Ideal.Quotient.nontrivial_iff.mpr htop
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty R (R ⧸ a b0)
  obtain ⟨hPprime, y', hPy⟩ := isAssociatedPrime_iff.mp hP
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y'
  have := hPprime
  have hmem : ∀ r, r ∈ P ↔ r * y ∈ a b0 := by
    intro r
    rw [hPy, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.Quotient.eq_zero_iff_mem]
    exact Iff.rfl
  have hAP : a b0 ≤ P := fun r hr => (hmem r).mpr (Ideal.mul_mem_right y _ hr)
  have hyA : y ∉ a b0 := fun h =>
    hPprime.ne_top ((Ideal.eq_top_iff_one P).mpr ((hmem 1).mpr (by rwa [one_mul])))
  have hIP : I ≤ P := by
    intro r hr
    have h1 : r ^ n ∈ a b0 := Submodule.mem_colon.mpr fun x _ => by
      rw [hIL _ (Ideal.pow_mem_pow hr n)]
      exact T.zero_mem
    exact hPprime.mem_of_pow_mem n (hAP h1)
  have hPS : Disjoint (P : Set R) (S : Set R) := by
    rw [Set.disjoint_left]
    intro s hsP hsS
    apply hyA
    refine Submodule.mem_colon.mpr fun x hx => ?_
    have h := Submodule.mem_colon.mp ((hmem s).mp hsP) x hx
    rw [mul_smul, hT] at h
    obtain ⟨t, ht, h⟩ := h
    exact (hT _).mpr ⟨t * s, S.mul_mem ht hsS, by rw [mul_smul, h]⟩
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul P
    (Submodule.map (LinearMap.lsmul R L y) (Submodule.span R (X b0)))
  have hk1 : (P ^ (k + 1) • ⊤ ⊓
      Submodule.map (LinearMap.lsmul R L y) (Submodule.span R (X b0)) : Submodule R L) ≤ T := by
    rw [hk (k + 1) (Nat.le_succ k), Nat.add_sub_cancel_left, pow_one, Submodule.smul_le]
    intro p hp z hz
    obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.mp hz.2
    have hpy : p * y ∈ T.colon (Submodule.span R (X b0) : Set L) := by
      rw [Submodule.colon_span]
      exact (hmem p).mp hp
    have h3 := Submodule.mem_colon.mp hpy x' hx'
    rw [mul_smul] at h3
    exact h3
  obtain ⟨b1, hb1⟩ := hyp P hIP hPS (k + 1)
  obtain ⟨b2, h21, h20⟩ := hdir b1 b0
  have hx2 : ∀ x ∈ X b2, ∃ t, t ∉ P ∧ (t * y) • x ∈ T := by
    intro x hx
    obtain ⟨t, htP, htx⟩ := hb1 x (h21 hx)
    refine ⟨t, htP, ?_⟩
    rw [mul_comm, mul_smul]
    exact hk1 (Submodule.mem_inf.mpr ⟨Submodule.smul_mem _ y htx,
      Submodule.mem_map.mpr ⟨t • x, Submodule.smul_mem _ t (Submodule.subset_span (h20 hx)), rfl⟩⟩)
  obtain ⟨G, hGsub, hGspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (X b2)).mp
    (IsNoetherian.noetherian (Submodule.span R (X b2)))
  choose! t ht using hx2
  have hτ : (∏ g ∈ G, t g) ∉ P := by
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨g, hg, h⟩
    exact (ht g (hGsub (Finset.mem_coe.mpr hg))).1 h
  apply hτ
  rw [hmem]
  apply hle b2
  show _ ∈ T.colon (X b2)
  rw [← Submodule.colon_span, hGspan, Submodule.colon_span, Submodule.mem_colon]
  intro g hg
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t (Finset.mem_coe.mp hg)
  have e : (∏ g ∈ G, t g) * y = c * (t g * y) := by
    rw [hc]
    ring
  rw [e, mul_smul]
  exact T.smul_mem c (ht g (hGsub hg)).2

end OMA.P_mo_438376

open CategoryTheory OMA.P_mo_438376

theorem OMA.solution : type_of% @OMA.S_mo_438376.main := by
  intro R _ _ I S J _ _ M N f hfin hyp j n
  classical
  have := (hfin j).1
  have := (hfin j).2
  let QC : Submodule R (N.obj j) :=
    LinearMap.range (f.app j).hom ⊔ (I ^ n) • (⊤ : Submodule R (N.obj j))
  let XK : (i : J) → (i ⟶ j) → ℕ → Set (Truncation I n (M.obj j)) := fun i u m =>
    {x | ∃ a : M.obj i,
      (∃ s ∈ S, s • (f.app i).hom a ∈ (I ^ (n + m)) • (⊤ : Submodule R (N.obj i))) ∧
      Submodule.Quotient.mk ((M.map u).hom a) = x}
  let XC : (i : J) → (i ⟶ j) → Set (N.obj j ⧸ QC) := fun i u =>
    {x | ∃ c : N.obj i, Submodule.Quotient.mk ((N.map u).hom c) = x}
  have hmonoK : ∀ (i : J) (u : i ⟶ j) (m : ℕ) (i' : J) (v : i' ⟶ i) (m' : ℕ), m ≤ m' →
      XK i' (v ≫ u) m' ⊆ XK i u m := by
    rintro i u m i' v m' hm x ⟨a, ⟨s, hs, h⟩, rfl⟩
    refine ⟨(M.map v).hom a, ⟨s, hs, ?_⟩, ?_⟩
    · have nat : (f.app i).hom ((M.map v).hom a) = (N.map v).hom ((f.app i').hom a) := by
        have h0 := congrArg (fun g => g.hom a) (f.naturality v)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h0
        exact h0
      rw [nat, ← LinearMap.map_smul]
      have h1 : s • (f.app i').hom a ∈ (I ^ (n + m)) • (⊤ : Submodule R (N.obj i')) :=
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) h
      exact Submodule.smul_top_le_comap_smul_top (I ^ (n + m)) (N.map v).hom h1
    · simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hmonoC : ∀ (i : J) (u : i ⟶ j) (i' : J) (v : i' ⟶ i), XC i' (v ≫ u) ⊆ XC i u := by
    rintro i u i' v x ⟨c, rfl⟩
    exact ⟨(N.map v).hom c, by
      simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]⟩
  let B := Σ i : J, (i ⟶ j) × ℕ
  have : Nonempty B := ⟨⟨j, 𝟙 j, 0⟩⟩
  have hdir : ∀ b1 b2 : B, ∃ b3 : B,
      (XK b3.1 b3.2.1 b3.2.2 ⊆ XK b1.1 b1.2.1 b1.2.2 ∧ XC b3.1 b3.2.1 ⊆ XC b1.1 b1.2.1) ∧
      (XK b3.1 b3.2.1 b3.2.2 ⊆ XK b2.1 b2.2.1 b2.2.2 ∧ XC b3.1 b3.2.1 ⊆ XC b2.1 b2.2.1) := by
    rintro ⟨i1, u1, m1⟩ ⟨i2, u2, m2⟩
    obtain ⟨W, v1, v2, e⟩ := IsCofiltered.cospan u1 u2
    have hK := hmonoK i2 u2 m2 W v2 (max m1 m2) (le_max_right _ _)
    have hC := hmonoC i2 u2 W v2
    rw [← e] at hK hC
    exact ⟨⟨W, v1 ≫ u1, max m1 m2⟩,
      ⟨hmonoK i1 u1 m1 W v1 (max m1 m2) (le_max_left _ _), hmonoC i1 u1 W v1⟩, hK, hC⟩
  have hP : ∀ (P : Ideal R) [P.IsPrime], I ≤ P → Disjoint (P : Set R) (S : Set R) →
      ∀ k : ℕ, ∃ b : B,
      (∀ x ∈ XK b.1 b.2.1 b.2.2, ∃ t, t ∉ P ∧
        t • x ∈ (P ^ k • ⊤ : Submodule R (Truncation I n (M.obj j)))) ∧
      (∀ x ∈ XC b.1 b.2.1, ∃ t, t ∉ P ∧ t • x ∈ (P ^ k • ⊤ : Submodule R (N.obj j ⧸ QC))) := by
    intro P _ hIP hPS k
    obtain ⟨i, u, m, hm, hker, hcok⟩ := hyp P hIP hPS j k
    refine ⟨⟨i, u, m⟩, ?_, ?_⟩
    · rintro x ⟨a, ⟨s, hs, h⟩, rfl⟩
      have hsP : s ∉ P := fun hsP => Set.disjoint_left.mp hPS hsP hs
      have h0 : localizedMap P P.primeCompl (le_refl m) (f.app i)
          (LocalizedModule.mk (Submodule.Quotient.mk a) 1) = 0 := by
        rw [lm_mk, mk_zero_iff]
        refine ⟨s, hsP, ?_⟩
        show s • (Submodule.Quotient.mk ((f.app i).hom a) : Truncation P m (N.obj i)) = 0
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mono_left ((Ideal.pow_right_mono hIP _).trans
          (Ideal.pow_le_pow_right (Nat.le_add_left m n))) h
      have h1 := hker _ h0
      rw [lm_mk, mk_zero_iff] at h1
      obtain ⟨t, htP, ht⟩ := h1
      refine ⟨t, htP, ?_⟩
      have ht' : t • (M.map u).hom a ∈ (P ^ k • ⊤ : Submodule R (M.obj j)) := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
        exact ht
      have h2 := Submodule.mem_map_of_mem
        (f := Submodule.mkQ ((I ^ n) • (⊤ : Submodule R (M.obj j)))) ht'
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at h2
      exact h2
    · rintro x ⟨c, rfl⟩
      obtain ⟨x0, hx0⟩ := hcok (LocalizedModule.mk (Submodule.Quotient.mk c) 1)
      induction x0 using LocalizedModule.induction_on with
      | h q s' =>
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        rw [lm_mk, lm_mk, LocalizedModule.mk_eq] at hx0
        obtain ⟨t, ht⟩ := hx0
        refine ⟨(t : R) * (s' : R), P.primeCompl.mul_mem t.2 s'.2, ?_⟩
        have ht2 : (t : R) • ((1 : R) • (Submodule.Quotient.mk ((f.app j).hom a) :
            N.obj j ⧸ (P ^ k • ⊤ : Submodule R (N.obj j)))) =
            (t : R) • ((s' : R) • Submodule.Quotient.mk ((N.map u).hom c)) := ht
        rw [one_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at ht2
        have hz := Submodule.mem_map_of_mem (f := QC.mkQ) ht2
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ] at hz
        have hfa : QC.mkQ ((f.app j).hom a) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact Submodule.mem_sup_left (LinearMap.mem_range_self _ a)
        simp only [map_sub, map_smul, hfa, smul_zero, zero_sub, neg_mem_iff] at hz
        rw [mul_smul]
        exact hz
  have hILK : ∀ r ∈ I ^ n, ∀ x : Truncation I n (M.obj j), r • x = 0 := by
    intro r hr x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  have hILC : ∀ r ∈ I ^ n, ∀ x : N.obj j ⧸ QC, r • x = 0 := by
    intro r hr x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul hr Submodule.mem_top)
  obtain ⟨bK, hbK⟩ := key I S n hILK (fun b : B => XK b.1 b.2.1 b.2.2)
    (fun b1 b2 => (hdir b1 b2).imp fun b3 h => ⟨h.1.1, h.2.1⟩)
    (fun P _ hIP hPS k => (hP P hIP hPS k).imp fun b h => h.1)
  obtain ⟨bC, hbC⟩ := key I S n hILC (fun b : B => XC b.1 b.2.1)
    (fun b1 b2 => (hdir b1 b2).imp fun b3 h => ⟨h.1.2, h.2.2⟩)
    (fun P _ hIP hPS k => (hP P hIP hPS k).imp fun b h => h.2)
  obtain ⟨⟨i, u, m⟩, ⟨hK3, -⟩, ⟨-, hC3⟩⟩ := hdir bK bC
  refine ⟨i, u, n + m, Nat.le_add_right n m, ?_, ?_⟩
  · intro x
    induction x using LocalizedModule.induction_on with
    | h q s0 =>
      intro hx
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [lm_mk, mk_zero_iff] at hx
      obtain ⟨s, hs, hsx⟩ := hx
      have hmem : (Submodule.Quotient.mk ((M.map u).hom a) : Truncation I n (M.obj j)) ∈
          XK i u m := by
        refine ⟨a, ⟨s, hs, ?_⟩, rfl⟩
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
        exact hsx
      obtain ⟨s2, hs2, h2⟩ := hbK _ (hK3 hmem)
      rw [lm_mk, mk_zero_iff]
      exact ⟨s2, hs2, h2⟩
  · intro y
    induction y using LocalizedModule.induction_on with
    | h q s0 =>
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨s2, hs2, h2⟩ := hbC _ (hC3 ⟨c, rfl⟩)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h2
      obtain ⟨_, ⟨a, rfl⟩, z, hz, e⟩ := Submodule.mem_sup.mp h2
      refine ⟨LocalizedModule.mk (Submodule.Quotient.mk a) (⟨s2, hs2⟩ * s0), ?_⟩
      rw [lm_mk, lm_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      have e' : (Submodule.Quotient.mk ((f.app j).hom a) : Truncation I n (N.obj j)) =
          (s2 : R) • Submodule.Quotient.mk ((N.map u).hom c) := by
        rw [← Submodule.Quotient.mk_smul, ← e, Submodule.Quotient.mk_add,
          (Submodule.Quotient.mk_eq_zero _).mpr hz, add_zero]
      show (1 : S) • s0 • (Submodule.Quotient.mk ((f.app j).hom a) :
          Truncation I n (N.obj j)) = (1 : S) • ((⟨s2, hs2⟩ : S) * s0) •
          (Submodule.Quotient.mk ((N.map u).hom c) : Truncation I n (N.obj j))
      rw [e', mul_comm, mul_smul]
      rfl
