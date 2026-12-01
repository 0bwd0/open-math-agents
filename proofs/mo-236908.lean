import OMAStatements.S_mo_236908

open OMA.S_mo_236908

namespace OMA.S_mo_236908.Proof

private lemma padicExtension_coeff (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    (x : MonoidAlgebra ℚ G) (g : G) :
    (padicExtension p G x).coeff g = (x.coeff g : ℚ_[p]) := by
  simp [padicExtension, MonoidAlgebra.mapRingHom]

private lemma padicExtension_of (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (g : G) :
    padicExtension p G (MonoidAlgebra.of ℚ G g) = MonoidAlgebra.of ℚ_[p] G g := by
  simp [padicExtension, MonoidAlgebra.mapRingHom]

private def mkPadicInt {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ℤ_[p] := ⟨x, hx⟩

private lemma z_smul_padic_coeff (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    (c : ℤ_[p]) (y : MonoidAlgebra ℚ_[p] G) (g : G) :
    (c • y).coeff g = (c : ℚ_[p]) * y.coeff g := by
  rw [MonoidAlgebra.coeff_smul, Finsupp.coe_smul, Pi.smul_apply, Algebra.smul_def]
  rfl

private lemma z_smul_eq_q_smul (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    (c : ℤ_[p]) (y : MonoidAlgebra ℚ_[p] G) :
    c • y = (c : ℚ_[p]) • y := by
  ext g
  rw [z_smul_padic_coeff, MonoidAlgebra.coeff_smul]
  rfl

private lemma mem_padicIntegralGroupRing_iff (p : ℕ) [Fact p.Prime] (G : Type) [Group G]
    [Finite G] (x : MonoidAlgebra ℚ_[p] G) :
    x ∈ padicIntegralGroupRing p G ↔ ∀ g : G, ‖x.coeff g‖ ≤ 1 := by
  haveI : Fintype G := Fintype.ofFinite G
  classical
  constructor
  · intro hx
    have hle : padicIntegralGroupRing p G ≤
        { carrier := {y : MonoidAlgebra ℚ_[p] G | ∀ g : G, ‖y.coeff g‖ ≤ 1}
          zero_mem' := fun g => by simp
          add_mem' := fun {y z} hy hz g =>
            (Padic.nonarchimedean (y.coeff g) (z.coeff g)).trans (max_le (hy g) (hz g))
          smul_mem' := fun c {y} hy g => by
            rw [z_smul_padic_coeff, norm_mul]
            exact mul_le_one₀ c.2 (norm_nonneg _) (hy g) } := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨h, rfl⟩ g
      simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
      by_cases hgh : h = g <;> simp [hgh]
    exact hle hx
  · intro hx
    have hsum : x = ∑ g : G, mkPadicInt (x.coeff g) (hx g) • MonoidAlgebra.of ℚ_[p] G g := by
      ext g
      rw [MonoidAlgebra.coeff_sum]
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, z_smul_padic_coeff,
        MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
      rw [Finset.sum_eq_single g]
      · simp [mkPadicInt]
      · intro h _ hhg
        simp [hhg]
      · intro hg
        exact absurd (Finset.mem_univ g) hg
    rw [hsum]
    refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨g, rfl⟩

private lemma padic_norm_sum_le_one {p : ℕ} [Fact p.Prime] {α : Type*} (s : Finset α)
    (f : α → ℚ_[p]) (hf : ∀ a ∈ s, ‖f a‖ ≤ 1) : ‖∑ a ∈ s, f a‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s)) (ih fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private lemma trace_lmul_monoidAlgebra {K : Type*} [Field K] (G : Type) [Group G] [Fintype G]
    (y : MonoidAlgebra K G) :
    LinearMap.trace K (MonoidAlgebra K G) (Algebra.lmul K (MonoidAlgebra K G) y) =
      (Fintype.card G : K) * y.coeff 1 := by
  classical
  let bG : Module.Basis G K (MonoidAlgebra K G) := MonoidAlgebra.basis G K
  rw [LinearMap.trace_eq_matrix_trace K bG]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
  have hentry : ∀ g : G,
      bG.repr ((Algebra.lmul K (MonoidAlgebra K G) y) (bG g)) g = y.coeff 1 := by
    intro g
    have hb : bG g = MonoidAlgebra.single g (1 : K) := by simp [bG, MonoidAlgebra.basis]
    change bG.repr (y * bG g) g = y.coeff 1
    have hrepr : ∀ z : MonoidAlgebra K G, bG.repr z g = z.coeff g := by
      intro z
      simp [bG, MonoidAlgebra.basis]
    rw [hrepr, hb, MonoidAlgebra.coeff_mul]
    simp only [MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [Finset.sum_eq_single (1 : G)]
    · simp
    · intro a _ ha1
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hbg : b = g
      · subst hbg
        have hne : a * b ≠ b := fun heq => ha1 (by simpa using congrArg (· * b⁻¹) heq)
        simp [hne]
      · simp [hbg]
    · intro h1
      exact absurd (Finset.mem_univ (1 : G)) h1
  simp_rw [hentry, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma order_norm_bound (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G]
    (Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G))
    (hΓ : IsOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ)
    (hZ : padicIntegralGroupRing p G ≤ Subalgebra.toSubmodule Γ) :
    ∀ x ∈ Γ, ∀ g : G, ‖(Fintype.card G : ℚ_[p]) * x.coeff g‖ ≤ 1 := by
  classical
  let M := Subalgebra.toSubmodule Γ
  have hfg : M.FG := hΓ.1
  have hspan : Submodule.span ℚ_[p] (Γ : Set (MonoidAlgebra ℚ_[p] G)) = ⊤ := hΓ.2
  have : Module.Finite ℤ_[p] M := Module.Finite.iff_fg.mpr hfg
  have : Module.IsTorsionFree ℤ_[p] (MonoidAlgebra ℚ_[p] G) := by
    refine Module.IsTorsionFree.of_smul_eq_zero ?_
    intro c x hcx
    by_cases hc : c = 0
    · left; exact hc
    · right
      ext g
      have hg := congrArg (fun z : MonoidAlgebra ℚ_[p] G => z.coeff g) hcx
      rw [z_smul_padic_coeff, MonoidAlgebra.coeff_zero] at hg
      have hc0 : (c : ℚ_[p]) ≠ 0 := fun h => hc (Subtype.ext h)
      exact (mul_eq_zero.mp hg).resolve_left hc0
  have : Module.Free ℤ_[p] M := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ_[p] M
  have : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ_[p] M
  let b : Module.Basis ι ℤ_[p] M := Module.Free.chooseBasis ℤ_[p] M
  let v : ι → MonoidAlgebra ℚ_[p] G := fun i => (b i : MonoidAlgebra ℚ_[p] G)
  have hv_ind : LinearIndependent ℚ_[p] v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    obtain ⟨⟨r, hr⟩, hr_int⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ_[p]) s c
    choose d hd using hr_int
    let d' : ι → ℤ_[p] := fun j => if hj : j ∈ s then d j hj else 0
    have hsum0 : (∑ j ∈ s, d' j • b j : M) = 0 := by
      apply Subtype.ext
      have h0 : (r : ℚ_[p]) • (∑ j ∈ s, c j • v j) = 0 := by rw [hc, smul_zero]
      rw [Finset.smul_sum] at h0
      have heq : ∑ j ∈ s, (r : ℚ_[p]) • (c j • v j) =
          ((∑ j ∈ s, d' j • b j : M) : MonoidAlgebra ℚ_[p] G) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Submodule.coe_smul]
        have hdj := hd j hj
        rw [smul_smul]
        change ((r : ℚ_[p]) * c j) • v j = ((d' j : ℤ_[p]) : ℚ_[p]) • v j
        have hdj' : (r : ℚ_[p]) * c j = ((d' j : ℤ_[p]) : ℚ_[p]) := by
          simp only [d', dif_pos hj]
          exact hdj.symm
        rw [hdj']
      rw [heq] at h0
      exact h0
    have hd0 := linearIndependent_iff'.mp b.linearIndependent s d' hsum0 i hi
    have hri := hd i hi
    have hdi : d' i = 0 := hd0
    simp only [d', dif_pos hi] at hdi
    rw [hdi, map_zero] at hri
    have hr0 : (r : ℚ_[p]) ≠ 0 := by
      intro hrz
      have hrz' : algebraMap ℤ_[p] ℚ_[p] r = 0 := hrz
      have : r = 0 := (IsFractionRing.injective ℤ_[p] ℚ_[p]) (by simpa using hrz')
      exact nonZeroDivisors.coe_ne_zero ⟨r, hr⟩ this
    exact (mul_eq_zero.mp hri.symm).resolve_left hr0
  have hv_span : ⊤ ≤ Submodule.span ℚ_[p] (Set.range v) := by
    rw [← hspan, Submodule.span_le]
    intro z hz
    have hz_eq : z = ∑ i : ι, ((b.repr ⟨z, hz⟩ i : ℤ_[p]) : ℚ_[p]) • v i := by
      have hrepr : (⟨z, hz⟩ : M) = ∑ i : ι, b.repr ⟨z, hz⟩ i • b i :=
        (b.sum_repr ⟨z, hz⟩).symm
      have hval := congrArg Subtype.val hrepr
      rw [Submodule.coe_sum] at hval
      refine hval.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [Submodule.coe_smul]
      exact z_smul_eq_q_smul p G _ _
    rw [hz_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bQ : Module.Basis ι ℚ_[p] (MonoidAlgebra ℚ_[p] G) := Module.Basis.mk hv_ind hv_span
  have htrace_mem : ∀ y ∈ Γ, ‖LinearMap.trace ℚ_[p] (MonoidAlgebra ℚ_[p] G)
      (Algebra.lmul ℚ_[p] (MonoidAlgebra ℚ_[p] G) y)‖ ≤ 1 := by
    intro y hy
    rw [LinearMap.trace_eq_matrix_trace ℚ_[p] bQ]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    refine padic_norm_sum_le_one _ _ fun i _ => ?_
    let yb : M := ⟨y * (b i : MonoidAlgebra ℚ_[p] G), Γ.mul_mem hy (b i).2⟩
    have hyb : (Algebra.lmul ℚ_[p] (MonoidAlgebra ℚ_[p] G) y) (bQ i) = (yb : MonoidAlgebra ℚ_[p] G) := by
      simp [bQ, v, yb]
    rw [hyb]
    have hsum : (yb : MonoidAlgebra ℚ_[p] G) =
        ∑ j : ι, ((b.repr yb j : ℤ_[p]) : ℚ_[p]) • bQ j := by
      have hb_repr : yb = ∑ j : ι, b.repr yb j • b j := (b.sum_repr yb).symm
      conv_lhs => rw [hb_repr, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul, z_smul_eq_q_smul]
      simp [bQ, v]
    rw [hsum, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
      Pi.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (b.repr yb i).2
  intro x hx g
  have hginv : MonoidAlgebra.of ℚ_[p] G g⁻¹ ∈ Γ :=
    hZ (Submodule.subset_span ⟨g⁻¹, rfl⟩)
  have hy_mem : x * MonoidAlgebra.of ℚ_[p] G g⁻¹ ∈ Γ := Γ.mul_mem hx hginv
  have htr := htrace_mem (x * MonoidAlgebra.of ℚ_[p] G g⁻¹) hy_mem
  rw [trace_lmul_monoidAlgebra] at htr
  have hval : (x * MonoidAlgebra.of ℚ_[p] G g⁻¹).coeff 1 = x.coeff g := by
    rw [MonoidAlgebra.coeff_mul]
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    rw [Finset.sum_eq_single g]
    · simp
    · intro a _ hag
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : b = g⁻¹
      · subst hb
        have hne : a * g⁻¹ ≠ 1 := fun heq => hag (by simpa using congrArg (· * g) heq)
        simp [hne]
      · simp [hb]
    · intro hg
      exact absurd (Finset.mem_univ g) hg
  rwa [hval] at htr

private lemma exists_maximal_padicOrder (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G] :
    ∃ Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
      IsMaximalOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ ∧
      padicIntegralGroupRing p G ≤ Subalgebra.toSubmodule Γ := by
  classical
  let N : ℚ_[p] := (Fintype.card G : ℚ_[p])
  have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let Mbound : Submodule ℤ_[p] (MonoidAlgebra ℚ_[p] G) :=
    Submodule.span ℤ_[p] (Set.range fun g : G => N⁻¹ • MonoidAlgebra.of ℚ_[p] G g)
  have hMbound_fg : Mbound.FG :=
    ⟨Finset.univ.image (fun g : G => N⁻¹ • MonoidAlgebra.of ℚ_[p] G g), by simp [Mbound]⟩
  have : Module.Finite ℤ_[p] Mbound := Module.Finite.iff_fg.mpr hMbound_fg
  have : IsNoetherian ℤ_[p] Mbound := isNoetherian_of_isNoetherianRing_of_finite ℤ_[p] Mbound
  have hZ_order : IsOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G)
      (Algebra.adjoin ℤ_[p] (Set.range (MonoidAlgebra.of ℚ_[p] G))) := by
    let Λ0 := Algebra.adjoin ℤ_[p] (Set.range (MonoidAlgebra.of ℚ_[p] G))
    have hsub_eq : Subalgebra.toSubmodule Λ0 = padicIntegralGroupRing p G := by
      refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨g, hg⟩ =>
        hg ▸ Algebra.subset_adjoin ⟨g, rfl⟩)
      intro x hx
      change x ∈ Λ0 at hx
      induction hx using Algebra.adjoin_induction with
      | mem y hy => exact Submodule.subset_span hy
      | algebraMap r =>
        have h1 : algebraMap ℤ_[p] (MonoidAlgebra ℚ_[p] G) r =
            r • MonoidAlgebra.of ℚ_[p] G 1 := by
          ext g
          rw [Algebra.algebraMap_eq_smul_one, z_smul_padic_coeff, z_smul_padic_coeff]
          simp [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.one_def]
        rw [h1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
      | mul y z _ _ hy hz =>
        rw [mem_padicIntegralGroupRing_iff] at hy hz ⊢
        intro g
        rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine padic_norm_sum_le_one _ _ fun a _ => ?_
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine padic_norm_sum_le_one _ _ fun b _ => ?_
        split_ifs
        · rw [norm_mul]
          exact mul_le_one₀ (hy a) (norm_nonneg _) (hz b)
        · simp
    refine ⟨?_, ?_⟩
    · rw [hsub_eq]
      exact ⟨Finset.univ.image (MonoidAlgebra.of ℚ_[p] G), by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
    · rw [eq_top_iff]
      intro x _
      have hG : x = ∑ g : G, x.coeff g • MonoidAlgebra.of ℚ_[p] G g := by
        ext h
        simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
      rw [hG]
      refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Algebra.subset_adjoin ⟨g, rfl⟩)
  have hle_Mbound : ∀ Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
      IsOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ →
      padicIntegralGroupRing p G ≤ Subalgebra.toSubmodule Γ →
      Subalgebra.toSubmodule Γ ≤ Mbound := by
    intro Γ hΓ hZ x hx
    have hbd := order_norm_bound p G Γ hΓ hZ x hx
    have hx' : x = ∑ g : G, mkPadicInt (N * x.coeff g) (hbd g) • (N⁻¹ • MonoidAlgebra.of ℚ_[p] G g) := by
      ext h
      change x.coeff h =
        (∑ g : G, mkPadicInt (N * x.coeff g) (hbd g) • (N⁻¹ • MonoidAlgebra.of ℚ_[p] G g)).coeff h
      simp_rw [z_smul_eq_q_smul, smul_smul]
      simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, Finsupp.single_apply, mkPadicInt]
      field_simp [hN_ne]
    rw [hx']
    refine Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨g, rfl⟩
  let S_ord : Set (Submodule ℤ_[p] Mbound) :=
    { K | ∃ Γ : Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G),
      IsOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) Γ ∧
      padicIntegralGroupRing p G ≤ Subalgebra.toSubmodule Γ ∧
      K = (Subalgebra.toSubmodule Γ).comap Mbound.subtype }
  have hS_ne : S_ord.Nonempty := by
    let Λ0 := Algebra.adjoin ℤ_[p] (Set.range (MonoidAlgebra.of ℚ_[p] G))
    have hZ0 : padicIntegralGroupRing p G ≤ Subalgebra.toSubmodule Λ0 :=
      Submodule.span_le.mpr fun _ ⟨g, hg⟩ => hg ▸ Algebra.subset_adjoin ⟨g, rfl⟩
    exact ⟨_, Λ0, hZ_order, hZ0, rfl⟩
  obtain ⟨Kmax, ⟨Γmax, hΓmax_ord, hΓmax_Z, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance S_ord hS_ne
  refine ⟨Γmax, ⟨hΓmax_ord, fun Γ' hΓ' hle => ?_⟩, hΓmax_Z⟩
  have hZ' : padicIntegralGroupRing p G ≤ Subalgebra.toSubmodule Γ' := hΓmax_Z.trans hle
  have hnotlt : ¬ (Subalgebra.toSubmodule Γmax).comap Mbound.subtype <
      (Subalgebra.toSubmodule Γ').comap Mbound.subtype :=
    hmax _ ⟨Γ', hΓ', hZ', rfl⟩
  ext x
  refine ⟨fun hx => ?_, fun hx => hle hx⟩
  by_contra hnx
  apply hnotlt
  refine lt_of_le_of_ne (Submodule.comap_mono hle) ?_
  intro heq
  have hxM : x ∈ Mbound := hle_Mbound Γ' hΓ' hZ' hx
  have hxK : (⟨x, hxM⟩ : Mbound) ∈ (Subalgebra.toSubmodule Γ').comap Mbound.subtype := hx
  rw [← heq] at hxK
  exact hnx hxK

private lemma rat_isInt_of_all_padic (q : ℚ)
    (hq : ∀ (p : ℕ) [Fact p.Prime], ‖(q : ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ, (z : ℚ) = q := by
  by_cases hden : q.den = 1
  · exact ⟨q.num, by rw [← Rat.num_div_den q, hden]; simp⟩
  exfalso
  let p := q.den.minFac
  have hp : p.Prime := Nat.minFac_prime hden
  haveI : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ q.den := Nat.minFac_dvd q.den
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hpndvd_abs : ¬ p ∣ q.num.natAbs := fun h =>
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h hpdvd)
  have hpndvd : ¬ (p : ℤ) ∣ q.num := fun h =>
    hpndvd_abs (Int.natCast_dvd.mp h)
  have hnorm_num : ‖(q.num : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.norm_intCast_eq_padic_norm]
    exact le_antisymm (q.num : ℤ_[p]).2
      (not_lt.mp fun h => hpndvd ((PadicInt.norm_int_lt_one_iff_dvd _).mp h))
  have hnorm_den_lt : ‖(q.den : ℚ_[p])‖ < 1 := by
    have hlt : ‖(q.den : ℤ_[p])‖ < 1 := PadicInt.norm_natCast_lt_one_iff.mpr hpdvd
    rw [PadicInt.norm_def] at hlt
    simpa using hlt
  have hden_ne : (q.den : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnorm_den_pos : 0 < ‖(q.den : ℚ_[p])‖ := norm_pos_iff.mpr hden_ne
  have hq_eq : (q : ℚ_[p]) = (q.num : ℚ_[p]) / (q.den : ℚ_[p]) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast
    rfl
  have hnorm_q : ‖(q : ℚ_[p])‖ = 1 / ‖(q.den : ℚ_[p])‖ := by
    rw [hq_eq, norm_div, hnorm_num]
  have hgt1 : 1 < ‖(q : ℚ_[p])‖ := by
    rw [hnorm_q, one_div]
    exact one_lt_inv₀ hnorm_den_pos |>.mpr hnorm_den_lt
  linarith [hq p]

private lemma padic_approx_div_pow (p : ℕ) [Fact p.Prime] (k : ℕ) (c : ℚ_[p])
    (hc : ‖(p ^ k : ℚ_[p]) * c‖ ≤ 1) :
    ∃ r : ℚ, ‖(r : ℚ_[p]) - c‖ ≤ 1 ∧ ∀ (q : ℕ) [Fact q.Prime], q ≠ p → ‖(r : ℚ_[q])‖ ≤ 1 := by
  let z : ℤ_[p] := ⟨(p ^ k : ℚ_[p]) * c, hc⟩
  let m : ℕ := z.appr k
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec k z)
  let r : ℚ := (m : ℚ) / (p ^ k : ℚ)
  have hp_pos : (0 : ℕ) < p := Fact.out (p := p.Prime) |>.pos
  have hpk_ne_p : (p ^ k : ℚ_[p]) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp_pos.ne')
  refine ⟨r, ?_, ?_⟩
  · have hdiff : (r : ℚ_[p]) - c = - (u : ℚ_[p]) := by
      have hu' : (z : ℚ_[p]) - (m : ℚ_[p]) = (p ^ k : ℚ_[p]) * (u : ℚ_[p]) := by
        have := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hu
        simpa [m] using this
      have hr : (r : ℚ_[p]) = (m : ℚ_[p]) / (p ^ k : ℚ_[p]) := by
        simp [r]
      rw [hr]
      have hz : (z : ℚ_[p]) = (p ^ k : ℚ_[p]) * c := rfl
      rw [hz] at hu'
      field_simp [hpk_ne_p]
      linear_combination -hu'
    rw [hdiff, norm_neg]
    exact u.2
  · intro q _ hqp
    have hq_prime : q.Prime := Fact.out
    have hp_prime : p.Prime := Fact.out
    have hndvd : ¬ q ∣ p ^ k := by
      intro hd
      have hqp' := hq_prime.dvd_of_dvd_pow hd
      exact hqp ((Nat.dvd_prime hp_prime).mp hqp' |>.resolve_left hq_prime.ne_one)
    have hnorm_den : ‖((p ^ k : ℕ) : ℚ_[q])‖ = 1 := by
      have hle : ‖((p ^ k : ℕ) : ℚ_[q])‖ ≤ 1 := ((p ^ k : ℕ) : ℤ_[q]).2
      have hge : 1 ≤ ‖((p ^ k : ℕ) : ℚ_[q])‖ := by
        refine not_lt.mp fun h => hndvd (PadicInt.norm_natCast_lt_one_iff.mp ?_)
        rw [PadicInt.norm_def]
        simpa using h
      exact le_antisymm hle hge
    have hrq : (r : ℚ_[q]) = (m : ℚ_[q]) / ((p ^ k : ℕ) : ℚ_[q]) := by
      simp [r]
    rw [hrq, norm_div, hnorm_den, div_one]
    exact (m : ℤ_[q]).2

end OMA.S_mo_236908.Proof

theorem OMA.solution : type_of% @OMA.S_mo_236908.main := by
  intro G _ _ S hS
  haveI : Fintype G := Fintype.ofFinite G
  classical
  let ΓS : ∀ (p : ℕ), [Fact p.Prime] → Subalgebra ℤ_[p] (MonoidAlgebra ℚ_[p] G) :=
    fun p _ => (OMA.S_mo_236908.Proof.exists_maximal_padicOrder p G).choose
  have hΓS_max : ∀ (p : ℕ) [Fact p.Prime],
      IsMaximalOrder ℤ_[p] ℚ_[p] (MonoidAlgebra ℚ_[p] G) (ΓS p) :=
    fun p _ => (OMA.S_mo_236908.Proof.exists_maximal_padicOrder p G).choose_spec.1
  have hΓS_Z : ∀ (p : ℕ) [Fact p.Prime],
      padicIntegralGroupRing p G ≤ Subalgebra.toSubmodule (ΓS p) :=
    fun p _ => (OMA.S_mo_236908.Proof.exists_maximal_padicOrder p G).choose_spec.2
  let Λ : Subalgebra ℤ (MonoidAlgebra ℚ G) :=
    { carrier := { x | (∀ (p : ℕ) [Fact p.Prime], p ∈ S → padicExtension p G x ∈ ΓS p) ∧
          (∀ (p : ℕ) [Fact p.Prime], p ∉ S → padicExtension p G x ∈ padicIntegralGroupRing p G) }
      zero_mem' := ⟨fun p _ _ => by simp, fun p _ _ => by simp⟩
      one_mem' := ⟨fun p _ _ => by simp, fun p _ _ => by
        rw [show padicExtension p G 1 = MonoidAlgebra.of ℚ_[p] G 1 by
          rw [map_one, MonoidAlgebra.one_def, MonoidAlgebra.of_apply]]
        exact Submodule.subset_span ⟨1, rfl⟩⟩
      add_mem' := fun {x y} hx hy =>
        ⟨fun p _ hp => by simpa using (ΓS p).add_mem (hx.1 p hp) (hy.1 p hp),
         fun p _ hp => by simpa using Submodule.add_mem _ (hx.2 p hp) (hy.2 p hp)⟩
      mul_mem' := fun {x y} hx hy =>
        ⟨fun p _ hp => by simpa using (ΓS p).mul_mem (hx.1 p hp) (hy.1 p hp),
         fun p _ hp => by
           rw [map_mul]
           have hmx := hx.2 p hp
           have hmy := hy.2 p hp
           rw [OMA.S_mo_236908.Proof.mem_padicIntegralGroupRing_iff] at hmx hmy ⊢
           intro g
           rw [MonoidAlgebra.coeff_mul, Finsupp.sum_fintype _ _ (fun _ => by simp)]
           refine OMA.S_mo_236908.Proof.padic_norm_sum_le_one _ _ fun a _ => ?_
           rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
           refine OMA.S_mo_236908.Proof.padic_norm_sum_le_one _ _ fun b _ => ?_
           split_ifs
           · rw [norm_mul]; exact mul_le_one₀ (hmx a) (norm_nonneg _) (hmy b)
           · simp⟩
      algebraMap_mem' := fun z =>
        ⟨fun p _ _ => by
          rw [Algebra.algebraMap_eq_smul_one, map_zsmul, map_one]
          exact zsmul_mem (ΓS p).one_mem z,
         fun p _ _ => by
          rw [Algebra.algebraMap_eq_smul_one, map_zsmul, map_one]
          have h1 : (1 : MonoidAlgebra ℚ_[p] G) ∈ padicIntegralGroupRing p G := by
            rw [show (1 : MonoidAlgebra ℚ_[p] G) = MonoidAlgebra.of ℚ_[p] G 1 by
              simp [MonoidAlgebra.one_def, MonoidAlgebra.of_apply]]
            exact Submodule.subset_span ⟨1, rfl⟩
          exact zsmul_mem h1 z⟩ }
  have hΛ_of : ∀ g : G, MonoidAlgebra.of ℚ G g ∈ Λ := by
    intro g
    refine ⟨fun p _ _ => ?_, fun p _ _ => ?_⟩
    · rw [OMA.S_mo_236908.Proof.padicExtension_of]
      exact hΓS_Z p (Submodule.subset_span ⟨g, rfl⟩)
    · rw [OMA.S_mo_236908.Proof.padicExtension_of]
      exact Submodule.subset_span ⟨g, rfl⟩
  have hΛ_order : IsOrder ℤ ℚ (MonoidAlgebra ℚ G) Λ := by
    let N : ℚ := (Fintype.card G : ℚ)
    have hN_ne : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    let Mbound : Submodule ℤ (MonoidAlgebra ℚ G) :=
      Submodule.span ℤ (Set.range fun g : G => N⁻¹ • MonoidAlgebra.of ℚ G g)
    have hMbound_fg : Mbound.FG :=
      ⟨Finset.univ.image (fun g : G => N⁻¹ • MonoidAlgebra.of ℚ G g), by simp [Mbound]⟩
    have hΛ_le : Subalgebra.toSubmodule Λ ≤ Mbound := by
      intro x hx
      have hcoord : ∀ g : G, ∃ z : ℤ, (z : ℚ) = N * x.coeff g := by
        intro g
        apply OMA.S_mo_236908.Proof.rat_isInt_of_all_padic
        intro p _
        by_cases hpS : p ∈ S
        · have hbd := OMA.S_mo_236908.Proof.order_norm_bound p G (ΓS p) (hΓS_max p).1
            (hΓS_Z p) (padicExtension p G x) (hx.1 p hpS) g
          simpa [N, OMA.S_mo_236908.Proof.padicExtension_coeff] using hbd
        · have hbd := (OMA.S_mo_236908.Proof.mem_padicIntegralGroupRing_iff p G _).mp
            (hx.2 p hpS) g
          rw [OMA.S_mo_236908.Proof.padicExtension_coeff] at hbd
          have : ‖((N * x.coeff g : ℚ) : ℚ_[p])‖ =
              ‖(Fintype.card G : ℚ_[p])‖ * ‖(x.coeff g : ℚ_[p])‖ := by
            push_cast [N]; rw [norm_mul]
          rw [this]
          exact mul_le_one₀ (Fintype.card G : ℤ_[p]).2 (norm_nonneg _) hbd
      choose z hz using hcoord
      have hx_eq : x = ∑ g : G, z g • (N⁻¹ • MonoidAlgebra.of ℚ G g) := by
        ext h
        change x.coeff h = (∑ g : G, z g • (N⁻¹ • MonoidAlgebra.of ℚ G g)).coeff h
        have hrhs : (∑ g : G, z g • (N⁻¹ • MonoidAlgebra.of ℚ G g)).coeff h = (z h : ℚ) * N⁻¹ := by
          simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, Finsupp.single_apply, zsmul_eq_mul]
        rw [hrhs, hz h]
        field_simp [hN_ne]
      rw [hx_eq]
      exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    have : Module.Finite ℤ Mbound := Module.Finite.iff_fg.mpr hMbound_fg
    have hMbound_noeth : IsNoetherian ℤ Mbound := isNoetherian_of_isNoetherianRing_of_finite ℤ Mbound
    have hΛ_fg : (Subalgebra.toSubmodule Λ).FG := by
      let Λ' : Submodule ℤ Mbound := (Subalgebra.toSubmodule Λ).comap Mbound.subtype
      have hΛ'_fg : Λ'.FG := hMbound_noeth.noetherian Λ'
      have hmap : Λ'.map Mbound.subtype = Subalgebra.toSubmodule Λ := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hΛ_le]
      rw [← hmap]
      exact hΛ'_fg.map Mbound.subtype
    refine ⟨hΛ_fg, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hG : x = ∑ g : G, x.coeff g • MonoidAlgebra.of ℚ G g := by
      ext h
      simp [MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    rw [hG]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _
      (Submodule.subset_span (hΛ_of g))
  refine ⟨Λ, hΛ_order, hΛ_of, ?_, ?_⟩
  · intro p _ hpS
    refine ⟨ΓS p, hΓS_max p, ?_⟩
    refine le_antisymm ?_ ?_
    · intro y hy
      have hbd := OMA.S_mo_236908.Proof.order_norm_bound p G (ΓS p) (hΓS_max p).1
        (hΓS_Z p) y hy
      let k := padicValNat p (Fintype.card G)
      let m := Fintype.card G / p ^ k
      have hp_prime : p.Prime := Fact.out
      have hpk_dvd : p ^ k ∣ Fintype.card G := pow_padicValNat_dvd
      have hcard_eq : Fintype.card G = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_ndvd : ¬ p ∣ m := by
        intro hpm
        have hp1 : p ^ (k + 1) ∣ Fintype.card G := by
          rw [hcard_eq, pow_succ]
          exact mul_dvd_mul_left (p ^ k) hpm
        have hle := padicValNat_dvd_iff_le Fintype.card_pos.ne' |>.mp hp1
        omega
      have hm_norm : ‖(m : ℚ_[p])‖ = 1 := by
        have hle : ‖(m : ℚ_[p])‖ ≤ 1 := (m : ℤ_[p]).2
        have hge : 1 ≤ ‖(m : ℚ_[p])‖ := by
          refine not_lt.mp fun h => hm_ndvd (PadicInt.norm_natCast_lt_one_iff.mp ?_)
          rw [PadicInt.norm_def]
          simpa using h
        exact le_antisymm hle hge
      have hbd_pk : ∀ g : G, ‖(p ^ k : ℚ_[p]) * y.coeff g‖ ≤ 1 := by
        intro g
        have hg := hbd g
        have hcast : (Fintype.card G : ℚ_[p]) = (m : ℚ_[p]) * (p ^ k : ℚ_[p]) := by
          rw [hcard_eq]
          push_cast
          ring
        rw [hcast, mul_assoc, norm_mul, hm_norm, one_mul] at hg
        exact hg
      have happrox : ∀ g : G, ∃ r : ℚ, ‖(r : ℚ_[p]) - y.coeff g‖ ≤ 1 ∧
          ∀ (q : ℕ) [Fact q.Prime], q ≠ p → ‖(r : ℚ_[q])‖ ≤ 1 :=
        fun g => OMA.S_mo_236908.Proof.padic_approx_div_pow p k (y.coeff g) (hbd_pk g)
      choose r hr_p hr_q using happrox
      let x : MonoidAlgebra ℚ G := ∑ g : G, r g • MonoidAlgebra.of ℚ G g
      have hx_coeff : ∀ g : G, x.coeff g = r g := by
        intro g
        simp [x, MonoidAlgebra.coeff_sum, MonoidAlgebra.of_apply, Finsupp.single_apply]
      have hy_diff : y - padicExtension p G x ∈ padicIntegralGroupRing p G := by
        rw [OMA.S_mo_236908.Proof.mem_padicIntegralGroupRing_iff]
        intro g
        rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
          OMA.S_mo_236908.Proof.padicExtension_coeff, hx_coeff, ← norm_neg, neg_sub]
        exact hr_p g
      have hx_mem : x ∈ Λ := by
        refine ⟨fun q hq_inst hqS => ?_, fun q hq_inst hqS => ?_⟩
        · by_cases hqp : q = p
          · subst hqp
            have hdiff : padicExtension q G x - y ∈ padicIntegralGroupRing q G := by
              simpa only [neg_sub] using Submodule.neg_mem _ hy_diff
            have hdiffΓ : padicExtension q G x - y ∈ ΓS q := hΓS_Z q hdiff
            simpa using (ΓS q).add_mem hdiffΓ hy
          · have hxq : padicExtension q G x ∈ padicIntegralGroupRing q G := by
              rw [OMA.S_mo_236908.Proof.mem_padicIntegralGroupRing_iff]
              intro g
              rw [OMA.S_mo_236908.Proof.padicExtension_coeff, hx_coeff]
              exact hr_q g q hqp
            exact hΓS_Z q hxq
        · have hqp : q ≠ p := fun h => hqS (h ▸ hpS)
          rw [OMA.S_mo_236908.Proof.mem_padicIntegralGroupRing_iff]
          intro g
          rw [OMA.S_mo_236908.Proof.padicExtension_coeff, hx_coeff]
          exact hr_q g q hqp
      have hZ_sub : padicIntegralGroupRing p G ≤ padicCompletion p G Λ :=
        Submodule.span_le.mpr fun _ ⟨g, hg⟩ =>
          hg ▸ OMA.S_mo_236908.Proof.padicExtension_of p G g ▸
            Submodule.subset_span ⟨MonoidAlgebra.of ℚ G g, hΛ_of g, rfl⟩
      have hy_eq : y = padicExtension p G x + (y - padicExtension p G x) := by abel
      rw [hy_eq]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨x, hx_mem, rfl⟩) (hZ_sub hy_diff)
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx.1 p hpS
  · intro p _ hpS
    refine le_antisymm ?_ ?_
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2 p hpS
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨g, rfl⟩
      rw [← OMA.S_mo_236908.Proof.padicExtension_of]
      exact Submodule.subset_span ⟨MonoidAlgebra.of ℚ G g, hΛ_of g, rfl⟩
