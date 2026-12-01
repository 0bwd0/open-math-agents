import OMAStatements.S_mo_443826

open Set Filter Topology
open scoped PowerSeries.WithPiTopology commutatorElement

namespace OMA.ProP443826

open OMA.S_mo_443826

private abbrev F := ZMod 5
private abbrev S := PowerSeries F
private abbrev GL2 (R : Type*) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R
private abbrev M2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private instance : CharP S 5 := charP_of_injective_ringHom (PowerSeries.C_injective (R := F)) 5

private def upper {R : Type*} [CommRing R] (t : R) : GL2 R where
  val := !![1, t; 0, 1]
  inv := !![1, -t; 0, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def lower {R : Type*} [CommRing R] (t : R) : GL2 R where
  val := !![1, 0; t, 1]
  inv := !![1, 0; -t, 1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem upper_zero {R : Type*} [CommRing R] : upper (0 : R) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.one_apply]

private theorem lower_zero {R : Type*} [CommRing R] : lower (0 : R) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, Matrix.one_apply]

private theorem upper_add {R : Type*} [CommRing R] (x y : R) :
    upper x * upper y = upper (x + y) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem lower_add {R : Type*} [CommRing R] (x y : R) :
    lower x * lower y = lower (x + y) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem upper_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    upper x ^ n = upper ((n : R) * x) := by
  induction n with
  | zero => simp [upper_zero]
  | succ n ih => rw [pow_succ, ih, upper_add, Nat.cast_succ, add_mul, one_mul]

private theorem lower_pow {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    lower x ^ n = lower ((n : R) * x) := by
  induction n with
  | zero => simp [lower_zero]
  | succ n ih => rw [pow_succ, ih, lower_add, Nat.cast_succ, add_mul, one_mul]

private theorem map_upper {R R' : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') (x : R) : Matrix.GeneralLinearGroup.map f (upper x) = upper (f x) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper]

private theorem map_lower {R R' : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') (x : R) : Matrix.GeneralLinearGroup.map f (lower x) = lower (f x) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lower]

private noncomputable def truncIdeal (n : ℕ) : Ideal S := Ideal.span {PowerSeries.X ^ n}
private abbrev Truncated (n : ℕ) := S ⧸ truncIdeal n

private theorem coeff_quotient_iff (n : ℕ) (f g : S) :
    Ideal.Quotient.mk (truncIdeal n) f = Ideal.Quotient.mk (truncIdeal n) g ↔
      ∀ k < n, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  rw [Ideal.Quotient.eq, truncIdeal, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

private theorem finite_truncated (n : ℕ) : Finite (Truncated n) := by
  let toTrunc (a : Fin n → F) : Truncated n :=
    Ideal.Quotient.mk (truncIdeal n) (PowerSeries.mk fun k => if h : k < n then a ⟨k, h⟩ else 0)
  apply Finite.of_surjective toTrunc
  intro y
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨fun k => PowerSeries.coeff k f, (coeff_quotient_iff n _ _).2 ?_⟩
  intro k hk
  simp [PowerSeries.coeff_mk, hk]

private noncomputable def reduce (n : ℕ) : GL2 S →* GL2 (Truncated n) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (truncIdeal n))

private theorem reduce_eq_one (n : ℕ) (g : GL2 S) :
    reduce n g = 1 ↔ ∀ (i j : Fin 2) (k : Fin n),
      PowerSeries.coeff k (g.val i j) = PowerSeries.coeff k ((1 : M2 S) i j) := by
  have hone (i j : Fin 2) :
      (Ideal.Quotient.mk (truncIdeal n)) ((1 : M2 S) i j) = (1 : M2 (Truncated n)) i j :=
    congrFun (congrFun (map_one (Ideal.Quotient.mk (truncIdeal n)).mapMatrix) i) j
  constructor
  · intro hg i j k
    have he := congrArg (fun u : GL2 (Truncated n) => u.val i j) hg
    change (Ideal.Quotient.mk (truncIdeal n)) (g.val i j) = (1 : M2 (Truncated n)) i j at he
    rw [← hone i j] at he
    exact (coeff_quotient_iff n _ _).1 he k.val k.isLt
  · intro hg
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (Ideal.Quotient.mk (truncIdeal n)) (g.val i j) = (1 : M2 (Truncated n)) i j
    rw [← hone i j]
    exact (coeff_quotient_iff n _ _).2 (fun k hk => hg i j ⟨k, hk⟩)

private theorem kernel_set (n : ℕ) :
    ((reduce n).ker : Set (GL2 S)) = ⋂ (i : Fin 2) (j : Fin 2) (k : Fin n),
      {g | PowerSeries.coeff k (g.val i j) = PowerSeries.coeff k ((1 : M2 S) i j)} := by
  ext g
  change reduce n g = 1 ↔ _
  simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using reduce_eq_one n g

private theorem continuous_entry (i j : Fin 2) (k : ℕ) :
    Continuous (fun g : GL2 S => PowerSeries.coeff k (g.val i j)) :=
  (PowerSeries.WithPiTopology.continuous_coeff F k).comp
    ((Units.continuous_val (M := M2 S)).matrix_elem i j)

private theorem kernel_open (n : ℕ) : IsOpen ((reduce n).ker : Set (GL2 S)) := by
  rw [kernel_set]
  refine isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite (fun j =>
    isOpen_iInter_of_finite (fun k => ?_)))
  change IsOpen ((fun g : GL2 S => PowerSeries.coeff k (g.val i j)) ⁻¹'
    {PowerSeries.coeff k ((1 : M2 S) i j)})
  exact (isOpen_discrete _).preimage (continuous_entry i j k)

private theorem kernel_closed (n : ℕ) : IsClosed ((reduce n).ker : Set (GL2 S)) := by
  rw [kernel_set]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
    isClosed_iInter (fun k => isClosed_singleton.preimage (continuous_entry i j k))))

private theorem kernel_basis (G : Subgroup (GL2 S)) (U : Set G) (hU : U ∈ 𝓝 (1 : G)) :
    ∃ n : ℕ, (((reduce n).comp G.subtype).ker : Set G) ⊆ U := by
  by_contra h
  have hn (n : ℕ) : ∃ a : G, reduce n a.val = 1 ∧ a ∉ U :=
    Set.not_subset.1 (fun hsub => h ⟨n, hsub⟩)
  choose a ha haU using hn
  have hentry (b : ℕ → GL2 S) (hb : ∀ n, reduce n (b n) = 1) :
      Tendsto (fun n => (b n).val) atTop (𝓝 (1 : M2 S)) := by
    apply tendsto_pi_nhds.2
    intro i
    apply tendsto_pi_nhds.2
    intro j
    apply (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto F _ _ _).2
    intro k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    exact ((reduce_eq_one n (b n)).1 (hb n) i j ⟨k, hn⟩).symm
  have ht : Tendsto a atTop (𝓝 (1 : G)) := by
    apply Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff.2
    apply Units.isEmbedding_embedProduct.tendsto_nhds_iff.2
    exact (hentry (fun n => (a n).val) ha).prodMk_nhds
      (MulOpposite.continuous_op.continuousAt.tendsto.comp <|
        hentry (fun n => (a n).val⁻¹) (fun n => by simp [ha n]))
  have hEv : ∀ᶠ n in atTop, a n ∈ U := ht hU
  obtain ⟨n, hn⟩ := hEv.exists
  exact haU n hn

private theorem power_in_kernel (g : GL2 S) (hg : reduce 1 g = 1) (n : ℕ) :
    reduce n (g ^ (5 ^ n : ℕ)) = 1 := by
  classical
  have hdiv (i j : Fin 2) : (PowerSeries.X : S) ∣ (g.val - 1) i j := by
    rw [← pow_one (PowerSeries.X : S), PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [Matrix.sub_apply, map_sub, sub_eq_zero]
    exact (reduce_eq_one 1 g).1 hg i j ⟨k, hk⟩
  choose entries hN using hdiv
  let N : M2 S := entries
  let Xmat : M2 S := algebraMap S (M2 S) PowerSeries.X
  have hX : g.val = 1 + Xmat * N := by
    apply sub_eq_iff_eq_add'.1
    apply Matrix.ext
    intro i j
    simpa [Xmat, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_mul] using hN i j
  have hcomm : Commute Xmat N := Algebra.commutes _ _
  have hpow : (g.val : M2 S) ^ (5 ^ n : ℕ) = 1 + Xmat ^ (5 ^ n : ℕ) * N ^ (5 ^ n : ℕ) := by
    rw [hX, add_pow_char_pow_of_commute (p := 5) (n := n) (Commute.one_left (Xmat * N)),
      one_pow, hcomm.mul_pow]
  let φ : M2 S →+* M2 (Truncated n) := (Ideal.Quotient.mk (truncIdeal n)).mapMatrix
  have hXq : (Ideal.Quotient.mk (truncIdeal n)) (PowerSeries.X ^ n) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (mem_singleton _))
  have hXn : φ Xmat ^ n = 0 := by
    rw [← map_pow, show Xmat ^ n = algebraMap S (M2 S) (PowerSeries.X ^ n) from
      (map_pow (algebraMap S (M2 S)) _ _).symm]
    apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j
      simpa [φ, Matrix.algebraMap_eq_diagonal] using hXq
    · simp [φ, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply_ne _ h, h]
  have hlarge (m : ℕ) : m ≤ (5 : ℕ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        have hp : 0 < (5 : ℕ) ^ m := by positivity
        omega
  have hnil : φ Xmat ^ (5 ^ n : ℕ) = 0 := by
    rw [show (5 ^ n : ℕ) = n + (5 ^ n - n) from (Nat.add_sub_of_le (hlarge n)).symm,
      pow_add, hXn, zero_mul]
  apply Units.ext
  change φ (g.val ^ (5 ^ n : ℕ)) = 1
  rw [hpow, map_add, map_one, map_mul, map_pow, hnil, zero_mul, add_zero]

private theorem finite_gl {R : Type*} [CommRing R] [Finite R] : Finite (GL2 R) :=
  Finite.of_injective (fun a : GL2 R => (a.val : Fin 2 → Fin 2 → R))
    (fun _ _ h => Units.ext h)

private theorem proP_closed (G : Subgroup (GL2 S)) (hG : IsClosed (G : Set (GL2 S)))
    (hker : G ≤ (reduce 1).ker) : ProP 5 G := by
  haveI : CompactSpace S := by
    change CompactSpace ((Unit →₀ ℕ) → F)
    infer_instance
  haveI : CompactSpace (M2 S) := by
    change CompactSpace (Fin 2 → Fin 2 → S)
    infer_instance
  refine ⟨isCompact_iff_compactSpace.mp hG.isCompact, ?_⟩
  intro U hU
  obtain ⟨n, hn⟩ := kernel_basis G U hU
  let φ := (reduce n).comp G.subtype
  haveI : Finite (Truncated n) := finite_truncated n
  haveI : Finite (GL2 (Truncated n)) := finite_gl
  let e := QuotientGroup.quotientKerEquivRange φ
  refine ⟨φ.ker, inferInstance, (kernel_open n).preimage continuous_subtype_val, hn,
    Finite.of_injective e e.injective, ?_⟩
  apply IsPGroup.of_injective (G := φ.range) (ϕ := e.toMonoidHom) ?_ e.injective
  rintro ⟨_, g, rfl⟩
  exact ⟨n, Subtype.ext (by
    change reduce n g.val ^ (5 ^ n : ℕ) = 1
    rw [← map_pow]
    exact power_in_kernel g.val (hker g.property) n)⟩


private theorem no_open_solvable {p : ℕ} [Fact p.Prime]
    {A G D : Type*} [Group A] [Group G] [Group D] [TopologicalSpace G]
    [Finite D] [Group.IsPerfect D] [Nontrivial D]
    (hPro : ProP p G) (inclusion : A →* G) (hi : Function.Injective inclusion)
    (specialize : A →* D) (hs : Function.Surjective specialize)
    (H : Subgroup G) (hH : IsOpen (H : Set G)) : ¬ Group.IsSolvable H := by
  intro hsolv
  haveI := hsolv
  obtain ⟨N, hnormal, _, hNH, _, hpg⟩ := hPro.2 H (hH.mem_nhds H.one_mem)
  haveI := hnormal
  let M := N.comap inclusion
  let B := M.map specialize
  letI : M.Normal := Subgroup.Normal.comap hnormal inclusion
  letI : B.Normal := Subgroup.Normal.map inferInstance specialize hs
  have hB : IsPGroup p (D ⧸ B) := by
    intro d
    obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective B d
    obtain ⟨a, rfl⟩ := hs d
    obtain ⟨k, hk⟩ := hpg (QuotientGroup.mk' N (inclusion a))
    have ha : inclusion (a ^ p ^ k) ∈ N := by
      apply (QuotientGroup.eq_one_iff _).1
      change (QuotientGroup.mk' N) (inclusion (a ^ p ^ k)) = 1
      simpa only [map_pow] using hk
    refine ⟨k, ?_⟩
    change ((QuotientGroup.mk' B) (specialize a)) ^ (p ^ k) = 1
    rw [← map_pow, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 ⟨a ^ p ^ k, ha, rfl⟩
  haveI : Group.IsNilpotent (D ⧸ B) := hB.isNilpotent
  have hBtop : B = ⊤ := by
    apply top_unique
    intro d _
    apply (QuotientGroup.eq_one_iff d).1
    by_cases hnt : Nontrivial (D ⧸ B)
    · exact (Group.IsPerfect.not_isSolvable (D ⧸ B) inferInstance).elim
    · exact (not_nontrivial_iff_subsingleton.1 hnt).elim _ _
  let lift : M →* H := (inclusion.comp M.subtype).codRestrict H (fun m => hNH m.property)
  haveI : Group.IsSolvable M :=
    Group.isSolvable_of_isSolvable_injective (f := lift) (fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h)))
  have hsurj : Function.Surjective (specialize.comp M.subtype) := by
    intro d
    have hd : d ∈ B := by rw [hBtop]; exact Subgroup.mem_top d
    obtain ⟨a, ha, rfl⟩ := hd
    exact ⟨⟨a, ha⟩, rfl⟩
  exact Group.IsPerfect.not_isSolvable D (Group.isSolvable_of_surjective hsurj)

private def aFinite : GL2 F := upper 1
private def bFinite : GL2 F := lower 1
private def D : Subgroup (GL2 F) := Subgroup.closure {aFinite, bFinite}

private theorem aFinite_mem : aFinite ∈ D := Subgroup.subset_closure (by simp)
private theorem bFinite_mem : bFinite ∈ D := Subgroup.subset_closure (by simp)

private theorem finite_commA :
    ⁅aFinite⁻¹ * aFinite⁻¹, bFinite * aFinite * bFinite * bFinite⁆ = aFinite := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem finite_commB :
    ⁅bFinite⁻¹ * bFinite⁻¹, aFinite * aFinite * bFinite * aFinite⁆ = bFinite := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private instance : Group.IsPerfect D := by
  apply Subgroup.isPerfect_iff.2
  apply le_antisymm
  · apply Subgroup.commutator_le.2
    exact fun a ha b hb => D.mul_mem (D.mul_mem (D.mul_mem ha hb) (D.inv_mem ha)) (D.inv_mem hb)
  · apply (Subgroup.closure_le _).2
    intro g hg
    rcases (Set.mem_insert_iff.1 hg) with h | h
    · subst g
      rw [← finite_commA]
      exact Subgroup.commutator_mem_commutator
        (D.mul_mem (D.inv_mem aFinite_mem) (D.inv_mem aFinite_mem))
        (D.mul_mem (D.mul_mem (D.mul_mem bFinite_mem aFinite_mem) bFinite_mem) bFinite_mem)
    · obtain rfl := Set.mem_singleton_iff.1 h
      rw [← finite_commB]
      exact Subgroup.commutator_mem_commutator
        (D.mul_mem (D.inv_mem bFinite_mem) (D.inv_mem bFinite_mem))
        (D.mul_mem (D.mul_mem (D.mul_mem aFinite_mem aFinite_mem) bFinite_mem) aFinite_mem)

private instance : Nontrivial D := by
  refine ⟨⟨⟨aFinite, aFinite_mem⟩, 1, ?_⟩⟩
  intro h
  have hc := congrArg (fun g : D => g.val.val 0 1) h
  change (1 : F) = 0 at hc
  exact (by decide : (1 : F) ≠ 0) hc

private instance : Finite D := by
  haveI : Finite (GL2 F) := finite_gl
  exact Finite.of_injective D.subtype Subtype.val_injective

private noncomputable def aPoly : GL2 (Polynomial F) := upper Polynomial.X
private noncomputable def bPoly : GL2 (Polynomial F) := lower Polynomial.X
private noncomputable def arithmetic : Subgroup (GL2 (Polynomial F)) := Subgroup.closure {aPoly, bPoly}

private noncomputable def evaluate : GL2 (Polynomial F) →* GL2 F :=
  Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom 1)

private theorem evaluate_range : arithmetic.map evaluate = D := by
  rw [arithmetic, MonoidHom.map_closure, Set.image_pair]
  simp [evaluate, aPoly, bPoly, map_upper, map_lower, aFinite, bFinite, D]

private noncomputable def intoSeries : GL2 (Polynomial F) →* GL2 S :=
  Matrix.GeneralLinearGroup.map Polynomial.coeToPowerSeries.ringHom

private theorem intoSeries_injective : Function.Injective intoSeries := by
  intro x y h
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply Polynomial.coe_injective F
  exact congrArg (fun a : GL2 S => a.val i j) h

private noncomputable def generated : Subgroup (GL2 S) := arithmetic.map intoSeries

private theorem generated_eq : generated = Subgroup.closure {upper (PowerSeries.X : S), lower PowerSeries.X} := by
  rw [generated, arithmetic, MonoidHom.map_closure, Set.image_pair]
  simp [intoSeries, aPoly, bPoly, map_upper, map_lower]

private noncomputable def G : Subgroup (GL2 S) := generated.topologicalClosure

private theorem G_closed : IsClosed (G : Set (GL2 S)) := generated.isClosed_topologicalClosure

private theorem G_in_kernel : G ≤ (reduce 1).ker := by
  apply generated.topologicalClosure_minimal ?_ (kernel_closed 1)
  rw [generated_eq]
  apply (Subgroup.closure_le _).2
  intro u hu
  have hX : (Ideal.Quotient.mk (truncIdeal 1)) (PowerSeries.X : S) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.2
    exact Ideal.subset_span (by simp)
  rcases Set.mem_insert_iff.1 hu with rfl | h
  · change reduce 1 (upper PowerSeries.X) = 1
    rw [reduce, map_upper, hX, upper_zero]
  · obtain rfl := Set.mem_singleton_iff.1 h
    change reduce 1 (lower PowerSeries.X) = 1
    rw [reduce, map_lower, hX, lower_zero]

private theorem G_no_open_solvable (H : Subgroup G) (hopen : IsOpen (H : Set G)) :
    ¬ Group.IsSolvable H := by
  let incl : arithmetic →* G := (intoSeries.comp arithmetic.subtype).codRestrict G
    (fun a => generated.le_topologicalClosure ⟨a, a.property, rfl⟩)
  let spec : arithmetic →* D := (evaluate.comp arithmetic.subtype).codRestrict D
    (fun a => evaluate_range ▸ (show evaluate a.val ∈ arithmetic.map evaluate from ⟨a, a.property, rfl⟩))
  have hi : Function.Injective incl := fun _ _ h => Subtype.ext (intoSeries_injective (congrArg Subtype.val h))
  have hs : Function.Surjective spec := by
    intro b
    have hb : b.val ∈ arithmetic.map evaluate := evaluate_range.symm ▸ b.property
    obtain ⟨a, ha, he⟩ := hb
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  exact no_open_solvable (proP_closed G G_closed G_in_kernel) incl hi spec hs H hopen

private noncomputable def aG : G :=
  ⟨upper PowerSeries.X, generated.le_topologicalClosure (generated_eq ▸ Subgroup.subset_closure (by simp))⟩

private noncomputable def bG : G :=
  ⟨lower PowerSeries.X, generated.le_topologicalClosure (generated_eq ▸ Subgroup.subset_closure (by simp))⟩

private theorem generate_G : (Subgroup.closure {aG, bG}).topologicalClosure = ⊤ := by
  have h : (Subgroup.closure {aG, bG}).map G.subtype = generated := by
    rw [MonoidHom.map_closure, Set.image_pair, generated_eq]
    rfl
  have h' : (G.subtype '' (Subgroup.closure {aG, bG} : Set G)) = (generated : Set (GL2 S)) := by
    rw [← h]
    rfl
  apply top_unique
  intro g _
  change g ∈ closure (Subgroup.closure {aG, bG} : Set G)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  change Subtype.val '' _ = _ at h'
  rw [h']
  exact g.property

private theorem aG_torsion : IsOfFinOrder aG := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨5, by decide, Subtype.ext ?_⟩
  change upper (PowerSeries.X : S) ^ 5 = 1
  rw [upper_pow, CharP.cast_eq_zero, zero_mul, upper_zero]

private theorem bG_torsion : IsOfFinOrder bG := by
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨5, by decide, Subtype.ext ?_⟩
  change lower (PowerSeries.X : S) ^ 5 = 1
  rw [lower_pow, CharP.cast_eq_zero, zero_mul, lower_zero]

end OMA.ProP443826

open OMA.S_mo_443826 OMA.ProP443826

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443826.main) := by
  classical
  intro h
  have hcase := (h 5).2 2 G G_closed (proP_closed G G_closed G_in_kernel)
    ⟨{aG, bG}, by simpa only [Finset.coe_insert, Finset.coe_singleton] using generate_G⟩
    G_no_open_solvable
  apply hcase
  apply top_unique
  rw [← generate_G]
  apply Subgroup.topologicalClosure_mono
  apply Subgroup.closure_mono
  intro g hg
  rcases Set.mem_insert_iff.1 hg with rfl | h
  · exact aG_torsion
  · obtain rfl := Set.mem_singleton_iff.1 h
    exact bG_torsion
