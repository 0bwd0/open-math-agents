import OMAStatements.S_mo_235984

open OMA.S_mo_235984

private lemma circle_exp_zsmul (k : ℤ) (x : ℝ) :
    Circle.exp ((k : ℝ) * x) = (Circle.exp x) ^ k := by
  induction k using Int.induction_on with
  | zero => simp [Circle.exp_zero]
  | succ n ih =>
    have ih' : Circle.exp ((n : ℝ) * x) = (Circle.exp x) ^ (n : ℤ) := by simpa using ih
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, add_mul, one_mul, Circle.exp_add, ih',
      zpow_add_one]
  | pred n ih =>
    have ih' : Circle.exp (-(n : ℝ) * x) = (Circle.exp x) ^ (-(n : ℤ)) := by simpa using ih
    rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one, sub_mul, one_mul,
      sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, ih', zpow_sub_one]

private lemma connectedComponentIn_subgroup {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (H : Subgroup G) :
    ∃ K : Subgroup G, (K : Set G) = connectedComponentIn (H : Set G) 1 := by
  let C : Set G := connectedComponentIn (H : Set G) 1
  have h1 : (1 : G) ∈ C :=
    (isPreconnected_singleton.subset_connectedComponentIn rfl
      (Set.singleton_subset_iff.mpr H.one_mem)) rfl
  have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
  refine ⟨{
    carrier := C
    one_mem' := h1
    inv_mem' := fun {a} ha => by
      have himg : IsPreconnected ((fun g : G => g⁻¹) '' C) :=
        hpre.image _ continuous_inv.continuousOn
      have h1img : (1 : G) ∈ (fun g : G => g⁻¹) '' C := ⟨1, h1, inv_one⟩
      have hsub : (fun g : G => g⁻¹) '' C ⊆ (H : Set G) := by
        rintro _ ⟨g, hg, rfl⟩
        exact H.inv_mem (connectedComponentIn_subset _ _ hg)
      exact himg.subset_connectedComponentIn h1img hsub ⟨a, ha, rfl⟩
    mul_mem' := fun {a b} ha hb => by
      have haH : a ∈ H := connectedComponentIn_subset _ _ ha
      have himg : IsPreconnected ((fun g : G => a * g) '' C) :=
        hpre.image _ (continuous_const_mul a).continuousOn
      have haimg : a ∈ (fun g : G => a * g) '' C := ⟨1, h1, mul_one a⟩
      have hsub : (fun g : G => a * g) '' C ⊆ (H : Set G) := by
        rintro _ ⟨g, hg, rfl⟩
        exact H.mul_mem haH (connectedComponentIn_subset _ _ hg)
      have hunion : IsPreconnected (C ∪ (fun g : G => a * g) '' C) :=
        hpre.union' ⟨a, ha, haimg⟩ himg
      have hsub_u : C ∪ (fun g : G => a * g) '' C ⊆ (H : Set G) :=
        Set.union_subset (connectedComponentIn_subset _ _) hsub
      exact hunion.subset_connectedComponentIn (Or.inl h1) hsub_u (Or.inr ⟨b, hb, rfl⟩)
  }, rfl⟩

private noncomputable def subcircleHom (n : ℕ) (k : ℕ) : Circle →* (Fin n → Circle) where
  toFun z j := z ^ ((k : ℤ) ^ (j : ℕ))
  map_one' := by ext j; simp
  map_mul' z w := by ext j; simp [mul_zpow]

private lemma subcircleHom_continuous (n : ℕ) (k : ℕ) : Continuous (subcircleHom n k) := by
  refine continuous_pi fun j => ?_
  exact continuous_zpow _

private lemma subcircleHom_injective {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Function.Injective (subcircleHom n k) := by
  intro z w h
  have := congrFun h ⟨0, hn⟩
  simpa [subcircleHom] using this

private lemma subcircle_isSubcircle {n : ℕ} (hn : 0 < n) (k : ℕ) :
    IsSubcircle (subcircleHom n k).range :=
  ⟨subcircleHom n k, subcircleHom_continuous n k, subcircleHom_injective hn k, rfl⟩

private lemma vandermonde_subcircles_top {n : ℕ} (C : Subgroup (Fin n → Circle))
    (ks : Fin n → ℕ) (hks : Function.Injective ks)
    (hsub : ∀ i : Fin n, (subcircleHom n (ks i)).range ≤ C) :
    C = ⊤ := by
  rw [eq_top_iff]
  intro w _
  let v : Fin n → ℝ := fun i => (ks i : ℝ)
  have hv_inj : Function.Injective v := fun a b h => hks (Nat.cast_injective h)
  let V : Matrix (Fin n) (Fin n) ℝ := (Matrix.vandermonde v).transpose
  have hVdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde, Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_Ioi] at hj
    exact sub_ne_zero.mpr (fun h => absurd (hv_inj h) hj.ne')
  have hθ : ∀ j : Fin n, ∃ t : ℝ, Circle.exp t = w j := fun j => Circle.exp_surjective (w j)
  choose θ hθ_eq using hθ
  let φ : Fin n → ℝ := V⁻¹.mulVec θ
  have hVφ : V.mulVec φ = θ := by
    have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hVdet
    dsimp [φ]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let z : Fin n → Circle := fun i => Circle.exp (φ i)
  have hw_eq : ∏ i : Fin n, subcircleHom n (ks i) (z i) = w := by
    ext j
    rw [Finset.prod_apply]
    have hterm : ∀ i : Fin n, subcircleHom n (ks i) (z i) j =
        Circle.exp (((ks i : ℤ) ^ (j : ℕ) : ℝ) * φ i) := by
      intro i
      change (Circle.exp (φ i)) ^ ((ks i : ℤ) ^ (j : ℕ)) = _
      rw [← circle_exp_zsmul]
      push_cast
      rfl
    simp only [hterm]
    have hprod_exp : ∀ (s : Finset (Fin n)) (g : Fin n → ℝ),
        ∏ i ∈ s, Circle.exp (g i) = Circle.exp (∑ i ∈ s, g i) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [Circle.exp_zero]
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has, Circle.exp_add, ih]
    rw [hprod_exp]
    have hsum : ∑ i : Fin n, ((ks i : ℤ) ^ (j : ℕ) : ℝ) * φ i = θ j := by
      have hj := congrFun hVφ j
      simpa [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply, v]
        using hj
    rw [hsum, hθ_eq j]
  rw [← hw_eq]
  refine C.prod_mem fun i _ => hsub i ⟨z i, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_235984.main := by
  intro n hn X _ _ _ hfin
  classical
  let T := Fin n → Circle
  have hcomp : ∀ x : X, ∃ K : Subgroup T,
      (K : Set T) = connectedComponentIn (MulAction.stabilizer T x : Set T) 1 :=
    fun x => connectedComponentIn_subgroup (MulAction.stabilizer T x)
  choose K hK using hcomp
  let CSet : Set (Subgroup T) := Set.range (fun x : X => K x)
  have hCSet_fin : CSet.Finite := by
    have hinj : Function.Injective (fun C : Subgroup T => (C : Set T)) :=
      SetLike.coe_injective
    have himg : ((fun C : Subgroup T => (C : Set T)) '' CSet) =
        Set.range (fun x : X => connectedComponentIn (MulAction.stabilizer T x : Set T) 1) := by
      ext s
      simp only [Set.mem_image, CSet, Set.mem_range]
      constructor
      · rintro ⟨C, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, (hK x).symm⟩
      · rintro ⟨x, rfl⟩
        exact ⟨K x, ⟨x, rfl⟩, hK x⟩
    rw [← Set.finite_image_iff hinj.injOn, himg]
    exact hfin
  let S : Finset (Subgroup T) := hCSet_fin.toFinset.filter (fun C => C ≠ ⊤)
  let N : ℕ := S.card * n + 1
  have hbad : ∀ C ∈ S, ((Finset.range N).filter (fun k => (subcircleHom n k).range ≤ C)).card ≤ n - 1 := by
    intro C hC
    have hne : C ≠ ⊤ := (Finset.mem_filter.mp hC).2
    let A := (Finset.range N).filter (fun k => (subcircleHom n k).range ≤ C)
    by_contra hlt
    have hn_le : n ≤ A.card := by
      change ¬ A.card ≤ n - 1 at hlt
      omega
    let e : Fin A.card ≃ A := A.equivFin.symm
    let ks : Fin n → ℕ := fun i => (e ⟨i, lt_of_lt_of_le i.isLt hn_le⟩).1
    have hks_inj : Function.Injective ks := by
      intro a b h
      have h1 : (⟨(a : ℕ), lt_of_lt_of_le a.isLt hn_le⟩ : Fin A.card) =
          ⟨(b : ℕ), lt_of_lt_of_le b.isLt hn_le⟩ :=
        e.injective (Subtype.ext h)
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    have hks_sub : ∀ i : Fin n, (subcircleHom n (ks i)).range ≤ C := by
      intro i
      exact (Finset.mem_filter.mp (e ⟨i, lt_of_lt_of_le i.isLt hn_le⟩).2).2
    exact hne (vandermonde_subcircles_top C ks hks_inj hks_sub)
  have hcover : (S.biUnion (fun C => (Finset.range N).filter (fun k => (subcircleHom n k).range ≤ C))).card < N := by
    calc (S.biUnion (fun C => (Finset.range N).filter (fun k => (subcircleHom n k).range ≤ C))).card
        ≤ ∑ C ∈ S, ((Finset.range N).filter (fun k => (subcircleHom n k).range ≤ C)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ S, (n - 1) := Finset.sum_le_sum hbad
      _ = S.card * (n - 1) := by simp
      _ < S.card * n + 1 := by
        have h1 : S.card * (n - 1) ≤ S.card * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
        omega
  have hex : (Finset.range N \ S.biUnion (fun C =>
      (Finset.range N).filter (fun k => (subcircleHom n k).range ≤ C))).Nonempty := by
    rw [← Finset.card_pos]
    have hs : S.biUnion (fun C => (Finset.range N).filter (fun k => (subcircleHom n k).range ≤ C)) ⊆
        Finset.range N := by
      intro k hk
      rw [Finset.mem_biUnion] at hk
      rcases hk with ⟨C, _, hmem⟩
      exact (Finset.mem_filter.mp hmem).1
    rw [Finset.card_sdiff_of_subset hs, Finset.card_range]
    omega
  obtain ⟨k₀, hk₀⟩ := hex
  rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion] at hk₀
  push Not at hk₀
  refine ⟨(subcircleHom n k₀).range, subcircle_isSubcircle hn k₀, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, MulAction.mem_fixedPoints]
  constructor
  · intro hx
    have hL_stab : ((subcircleHom n k₀).range : Set T) ⊆ (MulAction.stabilizer T x : Set T) := by
      rintro g ⟨z, rfl⟩
      exact hx (subcircleHom n k₀ z) ⟨z, rfl⟩
    have hL_conn : IsPreconnected ((subcircleHom n k₀).range : Set T) := by
      have hconn := (isConnected_univ (α := Circle)).isPreconnected.image _
        (subcircleHom_continuous n k₀).continuousOn
      simpa [MonoidHom.coe_range] using hconn
    have h1L : (1 : T) ∈ ((subcircleHom n k₀).range : Set T) :=
      (subcircleHom n k₀).range.one_mem
    have hL_C : (subcircleHom n k₀).range ≤ K x := by
      intro g hg
      change g ∈ (K x : Set T)
      rw [hK x]
      exact hL_conn.subset_connectedComponentIn h1L hL_stab hg
    have hK_top : K x = ⊤ := by
      by_contra hne
      have hmemS : K x ∈ S := Finset.mem_filter.mpr ⟨hCSet_fin.mem_toFinset.mpr ⟨x, rfl⟩, hne⟩
      exact hk₀.2 (K x) hmemS (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk₀.1, hL_C⟩)
    intro g
    have hgK : g ∈ (K x : Set T) := by rw [hK_top]; trivial
    rw [hK x] at hgK
    exact connectedComponentIn_subset (MulAction.stabilizer T x : Set T) 1 hgK
  · intro hx g _
    exact hx g
