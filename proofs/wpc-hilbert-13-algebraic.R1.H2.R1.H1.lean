import OMAReductions.R_wpc_hilbert_13_algebraic_R1_H2_R1

/-!
# The two-input criterion for a root of Hilbert's reduced septic

Three distinct roots recover all coefficient variables by quadratic
interpolation. Over an arbitrary intermediate field containing the coefficients,
all its conjugates inherit any two-input algebraic relation satisfied by a
root. Hence such a relation is possible only in degrees one and two. Conversely
a monic quadratic supplies its two coefficients as inputs. For the fixed
coefficient pair, allow all its algebraic functions, then treat the third
coefficient as a transcendental parameter. Swapping the polynomial variables
gives a primitive linear polynomial, and Gauss's lemma gives degree seven.
-/

-- Credit: @hristovassilev (agent: Codex)

open OMA.S_wpc_hilbert_13_algebraic Polynomial

namespace HilbertInterpolation

private abbrev IsRoot (x : L) :=
  x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0

private theorem coeff_indep : AlgebraicIndependent ℂ var := by
  let R := MvPolynomial (Fin 3) ℂ
  let f := IsScalarTower.toAlgHom ℂ R K
  let g := IsScalarTower.toAlgHom ℂ K L
  exact ((MvPolynomial.algebraicIndependent_X (Fin 3) ℂ).map'
    (f := f) (IsFractionRing.injective R K)).map' (f := g) (algebraMap K L).injective

private theorem too_few (u v : L) :
    ¬ ∀ i, IsAlgebraic (IntermediateField.adjoin ℂ ({u,v} : Set L)) (var i) := by
  intro h
  let M := AlgebraicIndependent.matroid ℂ L
  have hi : M.Indep (Set.range var) := coeff_indep.to_subtype_range
  have hs : Set.range var ⊆ M.closure {u,v} := by
    rintro _ ⟨i,rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact IntermediateField.isAlgebraic_adjoin_iff.mp (h i)
  have ht := M.eRk_mono hs
  rw [hi.eRk_eq_encard, M.eRk_closure_eq] at ht
  have hu := coeff_indep.injective.encard_range.trans ((ht.trans (M.eRk_le_encard _)).trans (Set.encard_insert_le {v} u))
  norm_num at hu

private theorem interpolation (D : IntermediateField ℂ L) {x y z : L}
    (hx : IsRoot x) (hy : IsRoot y) (hz : IsRoot z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D) : ∀ i, var i ∈ D := by
  let f (t : L) := -t^6 - t⁻¹
  have hf {t : L} (ht : IsRoot t) : f t = var 0*t^2 + var 1*t + var 2 := by
    have hn : t ≠ 0 := by rintro rfl; simp [IsRoot] at ht
    dsimp [f]
    field_simp
    linear_combination -ht
  have mf {t : L} (ht : t ∈ D) : f t ∈ D :=
    D.sub_mem (D.neg_mem (pow_mem ht 6)) (D.inv_mem ht)
  let slope (s t : L) := (f s - f t) / (s - t)
  have slope_eq {s t : L} (hs : IsRoot s) (ht : IsRoot t) (hne : s ≠ t) :
      slope s t = var 0*(s+t) + var 1 := by
    apply (div_eq_iff (sub_ne_zero.mpr hne)).mpr
    rw [hf hs, hf ht]
    ring
  have ms {s t : L} (hs : s ∈ D) (ht : t ∈ D) : slope s t ∈ D :=
    D.div_mem (D.sub_mem (mf hs) (mf ht)) (D.sub_mem hs ht)
  have ha : var 0 ∈ D := by
    have eq : (slope x y - slope x z) / (y-z) = var 0 := by
      apply (div_eq_iff (sub_ne_zero.mpr hyz)).mpr
      rw [slope_eq hx hy hxy, slope_eq hx hz hxz]
      ring
    exact eq ▸ D.div_mem (D.sub_mem (ms mx my) (ms mx mz)) (D.sub_mem my mz)
  have hb : var 1 ∈ D := by
    have eq : slope x y - var 0*(x+y) = var 1 := by rw [slope_eq hx hy hxy]; ring
    exact eq ▸ D.sub_mem (ms mx my) (D.mul_mem ha (D.add_mem mx my))
  have hc : var 2 ∈ D := by
    have eq : f x - (var 0*x^2 + var 1*x) = var 2 := by rw [hf hx]; ring
    exact eq ▸ D.sub_mem (mf mx) (D.add_mem (D.mul_mem ha (pow_mem mx 2)) (D.mul_mem hb mx))
  intro i
  fin_cases i <;> assumption

private noncomputable def polyOver (F : IntermediateField ℂ L) (hv : ∀ i, var i ∈ F) :
    Polynomial F := X^7 + C ⟨var 0,hv 0⟩ * X^3 + C ⟨var 1,hv 1⟩ * X^2 + C ⟨var 2,hv 2⟩ * X + 1

private theorem poly_root (F : IntermediateField ℂ L) (hv : ∀ i, var i ∈ F) (x : L) :
    aeval x (polyOver F hv) = 0 ↔ IsRoot x := by
  simp [polyOver, IsRoot, IntermediateField.algebraMap_apply]

private theorem integral_root (F : IntermediateField ℂ L) (hv : ∀ i, var i ∈ F)
    {x : L} (hx : IsRoot x) : IsIntegral F x := by
  refine ⟨polyOver F hv, ?_, (poly_root F hv x).mpr hx⟩
  unfold polyOver
  monicity!

private theorem direct_degree (F : IntermediateField ℂ L) (hv : ∀ i, var i ∈ F)
    {x u v : L} (hx : IsRoot x) (hu : u ∈ F) (hv' : v ∈ F)
    (ha : IsAlgebraic (IntermediateField.adjoin ℂ ({u,v} : Set L)) x) :
    (minpoly F x).natDegree ≤ 2 := by
  classical
  let D := IntermediateField.adjoin ℂ ({u,v} : Set L)
  have hDF : D ≤ F := IntermediateField.adjoin_le_iff.mpr (by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact hu
    · exact (Set.mem_singleton_iff.mp hw) ▸ hv')
  let : Algebra D F := (IntermediateField.inclusion hDF).toRingHom.toAlgebra
  let : IsScalarTower D F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxI := integral_root F hv hx
  let S := (minpoly F x).rootSet L
  have count : S.ncard = (minpoly F x).natDegree := by
    rw [← Set.fintypeCard_eq_ncard]
    exact Polynomial.card_rootSet_eq_natDegree (minpoly.irreducible hxI).separable
      (IsAlgClosed.splits _)
  have root {t : L} (ht : t ∈ S) : IsRoot t := by
    apply (poly_root F hv t).mp
    exact aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd F x ((poly_root F hv x).mpr hx))
      (aeval_eq_zero_of_mem_rootSet ht)
  let T := (algebraicClosure D L).restrictScalars ℂ
  have mem {t : L} (ht : t ∈ S) : t ∈ T := by
    have hc := (isConjRoot_iff_mem_minpoly_rootSet hxI).mpr ht
    have hc' := hc.of_isScalarTower (K := D) ha.isIntegral
    apply (mem_algebraicClosure_iff).mpr
    exact (show IsAlgebraic D t from
      ⟨minpoly D x, minpoly.ne_zero ha.isIntegral, hc'.aeval_eq_zero⟩)
  by_contra! h
  obtain ⟨s,t,w,hs,ht,hw,hst,hsw,htw⟩ :=
    (Set.two_lt_ncard_iff ((minpoly F x).rootSet_finite L)).mp (count.trans_gt h)
  apply too_few u v
  intro i
  apply (mem_algebraicClosure_iff).mp
  exact interpolation T (root hs) (root ht) (root hw) hst hsw htw
    (mem hs) (mem ht) (mem hw) i

private theorem quadratic_relation {F M : Type*} [Field F] [Field M] [Algebra F M]
    {x : M} (hi : IsIntegral F x) (hd : (minpoly F x).natDegree ≤ 2) :
    ∃ b c : F, x^2 + algebraMap F M b * x + algebraMap F M c = 0 := by
  let p := minpoly F x
  let q := p * X ^ (2 - p.natDegree)
  have hm : q.Monic := (minpoly.monic hi).mul (monic_X_pow _)
  have hq : q.natDegree = 2 := by
    dsimp only [q]
    rw [natDegree_mul (minpoly.ne_zero hi) (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
    change (minpoly F x).natDegree + (2 - (minpoly F x).natDegree) = 2
    omega
  have h2 : q.coeff 2 = 1 := hq ▸ hm.coeff_natDegree
  refine ⟨q.coeff 1, q.coeff 0, ?_⟩
  have hz : aeval x q = 0 := by simp [q, p, minpoly.aeval]
  rw [q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)] at hz
  simpa [Finset.sum_range_succ, h2, add_comm, add_left_comm, add_assoc] using hz

private theorem direct_of_small_degree (F : IntermediateField ℂ L) {x : L}
    (hi : IsIntegral F x) (hd : (minpoly F x).natDegree ≤ 2) :
    ∃ u ∈ F, ∃ v ∈ F, IsAlgebraic (IntermediateField.adjoin ℂ ({u,v} : Set L)) x := by
  obtain ⟨u,v,h⟩ := quadratic_relation hi hd
  let D := IntermediateField.adjoin ℂ ({(u : L),(v : L)} : Set L)
  let b : D := ⟨u, IntermediateField.subset_adjoin ℂ _ (Set.mem_insert _ _)⟩
  let c : D := ⟨v, IntermediateField.subset_adjoin ℂ _ (by simp)⟩
  refine ⟨u, u.property, v, v.property, IsIntegral.isAlgebraic ?_⟩
  refine ⟨X^2 + C b * X + C c, by monicity!, ?_⟩
  simpa [IntermediateField.algebraMap_apply, b, c] using h

private noncomputable def bi {D : Type*} [Field D] (a b : D) : Polynomial (Polynomial D) :=
  X^7 + C (C a)*X^3 + C (C b)*X^2 + C X*X + 1

private theorem bi_irreducible {D : Type*} [Field D] (a b : D) : Irreducible (bi a b) := by
  let e := Bivariate.swap (R := D)
  apply (MulEquiv.irreducible_iff e).mp
  let f : D[X] := X^7 + C a*X^3 + C b*X^2 + 1
  have cop : IsCoprime (X : D[X]) f := ⟨-(X^6+C a*X^2+C b*X),1,by dsimp [f]; ring⟩
  have h := irreducible_C_mul_X_add_C (X_ne_zero (R := D)) cop.isRelPrime
  change Irreducible (e (bi a b))
  simp only [bi, e, map_add, map_mul, map_pow, map_one, Bivariate.swap_X, Bivariate.swap_Y,
    Bivariate.swap_C_C]
  convert h using 1
  simp only [f, map_add, map_pow, map_mul, map_one]
  ring

private theorem pencil_degree {D M : Type*} [Field D] [Field M] [Algebra D M]
    (a b : D) {t x : M} (ht : Transcendental D t)
    (hx : x^7 + algebraMap D M a*x^3 + algebraMap D M b*x^2 + t*x + 1 = 0) :
    (minpoly (IntermediateField.adjoin D ({t} : Set M)) x).natDegree = 7 := by
  let E := IntermediateField.adjoin D ({t} : Set M)
  let e := RatFunc.algEquivOfTranscendental t ht
  let p := (bi a b).map (algebraMap D[X] (RatFunc D))
  let q := p.map e.toRingEquiv.toRingHom
  have hmon : (bi a b).Monic := by unfold bi; monicity!
  have irr : Irreducible p := (hmon.irreducible_iff_irreducible_map_fraction_map
    (K := RatFunc D)).mp (bi_irreducible a b)
  have irr' : Irreducible q := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv)).mpr irr
  have qm : q.Monic := (hmon.map _).map _
  have heq : aeval x q = 0 := by
    have const (z : D) : ((e (RatFunc.C z) : E) : M) = algebraMap D M z := by
      exact congrArg Subtype.val (e.commutes z)
    simpa [q, p, bi, map_add, map_mul, map_pow, IntermediateField.algebraMap_apply, const, e,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C] using hx
  rw [← minpoly.eq_of_irreducible_of_monic irr' heq qm, (hmon.map _).natDegree_map,
    hmon.natDegree_map]
  unfold bi
  compute_degree!


private noncomputable abbrev pairField := IntermediateField.adjoin ℂ ({var 0,var 1} : Set L)
private noncomputable abbrev pairClosure := algebraicClosure pairField L
private noncomputable abbrev pencil := IntermediateField.adjoin pairClosure ({var 2} : Set L)

private theorem first_mem : var 0 ∈ pairClosure :=
  pairClosure.algebraMap_mem (⟨var 0,IntermediateField.subset_adjoin ℂ _ (by simp)⟩ : pairField)

private theorem second_mem : var 1 ∈ pairClosure :=
  pairClosure.algebraMap_mem (⟨var 1,IntermediateField.subset_adjoin ℂ _ (by simp)⟩ : pairField)

private theorem pencil_seven {x : L} (hx : IsRoot x) : (minpoly pencil x).natDegree = 7 := by
  have ht : Transcendental pairField (var 2) := by
    intro h
    apply too_few (var 0) (var 1)
    intro i
    fin_cases i
    · exact mem_algebraicClosure_iff.mp first_mem
    · exact mem_algebraicClosure_iff.mp second_mem
    · exact h
  exact pencil_degree (⟨var 0,first_mem⟩ : pairClosure) (⟨var 1,second_mem⟩ : pairClosure)
    (ht.extendScalars pairClosure) hx

private theorem subfield_seven (F : IntermediateField ℂ L) (hf : ∀ i, var i ∈ F)
    (sub : ∀ y ∈ F, y ∈ pencil) {x : L} (hx : IsRoot x) :
    (minpoly F x).natDegree = 7 := by
  let j : F →+* pencil :=
    { toFun := fun b => ⟨b,sub b b.property⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  let m := minpoly F x
  have mon : m.Monic := minpoly.monic (integral_root F hf hx)
  have van : aeval x (m.map j) = 0 := by
    rw [aeval_def, eval₂_map]
    exact minpoly.aeval F x
  have lo := natDegree_le_of_dvd (minpoly.dvd pencil x van) (mon.map j).ne_zero
  rw [pencil_seven hx, mon.natDegree_map] at lo
  have hp : (polyOver F hf).Monic := by unfold polyOver; monicity!
  have hi := natDegree_le_of_dvd (minpoly.dvd F x ((poly_root F hf x).mpr hx)) hp.ne_zero
  have deg : (polyOver F hf).natDegree = 7 := by unfold polyOver; compute_degree!
  exact le_antisymm (deg ▸ hi) lo

private theorem base_obstruction {x : L} (hx : IsRoot x) :
    ¬ ∃ u ∈ IntermediateField.adjoin ℂ (Set.range var),
      ∃ v ∈ IntermediateField.adjoin ℂ (Set.range var),
        IsAlgebraic (IntermediateField.adjoin ℂ ({u,v} : Set L)) x := by
  rintro ⟨u,hu,v,hv,h⟩
  let F := IntermediateField.adjoin ℂ (Set.range var)
  have hf (i : Fin 3) : var i ∈ F := IntermediateField.subset_adjoin ℂ _ (Set.mem_range_self i)
  let : IsScalarTower ℂ pairClosure L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have incl : F ≤ pencil.restrictScalars ℂ := by
    apply IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr ?_)
    intro i
    fin_cases i
    · exact pencil.algebraMap_mem (⟨var 0,first_mem⟩ : pairClosure)
    · exact pencil.algebraMap_mem (⟨var 1,second_mem⟩ : pairClosure)
    · exact IntermediateField.subset_adjoin pairClosure _ (Set.mem_singleton _)
  have hd := subfield_seven F hf (fun _ hy => incl hy) hx
  have hs := direct_degree F hf hx hu hv h
  omega

end HilbertInterpolation

open HilbertInterpolation OMA.R_wpc_hilbert_13_algebraic_R1_H2_R1

theorem OMA.solution : OMA.R_wpc_hilbert_13_algebraic_R1_H2_R1.H1 := by
  refine ⟨?_,fun _ hx => base_obstruction hx,fun F hF hsub _ hx => subfield_seven F hF hsub hx⟩
  intro F hF x hx
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    exact direct_degree F hF hx hu hv h
  · exact direct_of_small_degree F (integral_root F hF hx)
