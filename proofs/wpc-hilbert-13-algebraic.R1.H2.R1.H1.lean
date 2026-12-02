import OMAReductions.R_wpc_hilbert_13_algebraic_R1_H2_R1

/-!
# The two-input criterion for a root of Hilbert's reduced septic

Three distinct roots recover all coefficient variables by quadratic
interpolation. Over an arbitrary intermediate field containing the coefficients,
all its conjugates inherit any two-input algebraic relation satisfied by a
root. Hence such a relation is possible only in degrees one and two. Conversely
a monic quadratic supplies its two coefficients as inputs. For the fixed
coefficient pair, allow all its algebraic functions and an arbitrary radical
of the third coefficient after translating by any such function. In reciprocal
radical coordinates, the swapped polynomial is Eisenstein at the original root
variable. Primitivity and Gauss's lemma preserve irreducibility over the
rational function field of the radical.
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

private noncomputable def plain {D : Type*} [Field D] (a b d : D) : D[X] :=
  X^7 + C a*X^3 + C b*X^2 + C d*X + 1

private theorem eisenstein {D : Type*} [Field D] (a b d : D) (n : ℕ) (hn : 0 < n) :
    Irreducible (C (plain a b d)*X^n + C X : Polynomial D[X]) := by
  let f := plain a b d
  let q := C f*X^n + C X
  have fc : f.coeff 0 = 1 := by simp [f, plain]
  have fne : f ≠ 0 := by intro h; simp [h] at fc
  have ltdeg : (C X : Polynomial D[X]).degree < (C f*X^n).degree := by
    rw [degree_C X_ne_zero, degree_C_mul_X_pow n fne]
    exact_mod_cast hn
  have dq : q.degree = n := (degree_add_eq_left_of_degree_lt ltdeg).trans (degree_C_mul_X_pow n fne)
  have lead : q.leadingCoeff = f := by
    dsimp only [q]
    rw [add_comm, leadingCoeff_add_of_degree_lt ltdeg]
    simp
  have cf (k : ℕ) : q.coeff k = (if k = n then f else 0) + (if k = 0 then X else 0) := by
    simp [q, coeff_C, eq_comm]
  let I : Ideal D[X] := Ideal.span {X}
  have cop : IsCoprime (X : D[X]) f :=
    ⟨-(X^6+C a*X^2+C b*X+C d),1,by dsimp [f, plain]; ring⟩
  apply irreducible_of_eisenstein_criterion (P := I)
  · exact (Ideal.span_singleton_prime X_ne_zero).mpr (irreducible_X.prime)
  · rw [lead, Ideal.mem_span_singleton, X_dvd_iff, fc]
    exact one_ne_zero
  · intro k hk
    rw [dq] at hk
    have ne : k ≠ n := by exact_mod_cast (ne_of_lt hk)
    rw [cf, if_neg ne, zero_add]
    split
    · exact Ideal.subset_span (Set.mem_singleton _)
    · exact I.zero_mem
  · rw [dq]
    exact_mod_cast hn
  · rw [cf, if_neg (Nat.ne_of_gt hn).symm, if_pos rfl, zero_add, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    intro bad
    have d := natDegree_le_of_dvd bad (X_ne_zero (R := D))
    simp at d
  · intro r hr
    have all := (C_dvd_iff_dvd_coeff r q).mp hr
    apply cop.isUnit_of_dvd'
    · simpa [cf, hn.ne', Ne.symm hn.ne'] using all 0
    · simpa [cf, hn.ne'] using all n

private noncomputable def raw {D : Type*} [Field D] (a b d : D) (n : ℕ) : Polynomial D[X] :=
  C (X^n) * ((plain a b d).map C) + X

private theorem raw_irreducible {D : Type*} [Field D] (a b d : D) (n : ℕ) (hn : 0 < n) :
    Irreducible (raw a b d n) := by
  let e := Bivariate.swap (R := D)
  apply (MulEquiv.irreducible_iff e).mp
  change Irreducible (Bivariate.swap (raw a b d n))
  simp only [raw, map_add, map_mul, Bivariate.swap_C, Bivariate.swap_Y,
    Bivariate.swap_map_C, map_pow, map_X]
  simpa only [mul_comm] using eisenstein a b d n hn

private theorem raw_primitive {D : Type*} [Field D] (a b d : D) (n : ℕ) :
    (raw a b d n).IsPrimitive := by
  intro r h
  have all := (C_dvd_iff_dvd_coeff r (raw a b d n)).mp h
  have h0 : r ∣ (X : D[X])^n := by
    simpa only [raw, coeff_add, coeff_C_mul, coeff_map,
      show (plain a b d).coeff 0 = 1 by simp [plain], map_one, mul_one, coeff_X_zero, add_zero]
      using all 0
  have c1 : (plain a b d).coeff 1 = d := by
    simp [plain, coeff_add, coeff_C_mul, coeff_X_pow, coeff_one]
  have eq : (raw a b d n).coeff 1 = X^n * C d + 1 := by
    simp only [raw, coeff_add, coeff_C_mul, coeff_map, c1, coeff_X_one]
  have h1 := eq ▸ all 1
  exact isUnit_of_dvd_one (by simpa using dvd_sub h1 (dvd_mul_of_dvd_left h0 (C d)))


private theorem radical_degree {D M : Type*} [Field D] [Field M] [Algebra D M]
    (a b d : D) {s x : M} (hs : Transcendental D s) (n : ℕ) (hn : 0 < n)
    (hx : s^n * (x^7 + algebraMap D M a*x^3 + algebraMap D M b*x^2 + algebraMap D M d*x + 1) + x = 0) :
    (minpoly (IntermediateField.adjoin D ({s} : Set M)) x).natDegree = 7 := by
  let E := IntermediateField.adjoin D ({s} : Set M)
  let e := RatFunc.algEquivOfTranscendental s hs
  let p := (raw a b d n).map (algebraMap D[X] (RatFunc D))
  let q := p.map e.toRingEquiv.toRingHom
  have irr : Irreducible p :=
    ((raw_primitive a b d n).irreducible_iff_irreducible_map_fraction_map (K := RatFunc D)).mp
      (raw_irreducible a b d n hn)
  have iq : Irreducible q := (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv)).mpr irr
  have heq : aeval x q = 0 := by
    have const (z : D) : ((e (RatFunc.C z) : E) : M) = algebraMap D M z :=
      congrArg Subtype.val (e.commutes z)
    simpa [q,p,raw,plain,map_add,map_mul,map_pow,IntermediateField.algebraMap_apply,const,e,
      RatFunc.algebraMap_X,RatFunc.algebraMap_C] using hx
  have hxI : IsIntegral E x := (show IsAlgebraic E x from ⟨q,iq.ne_zero,heq⟩).isIntegral
  have assoc := (minpoly.irreducible hxI).associated_of_dvd iq (minpoly.dvd E x heq)
  have equal := le_antisymm (natDegree_le_of_dvd assoc.dvd iq.ne_zero)
    (natDegree_le_of_dvd assoc.symm.dvd (minpoly.ne_zero hxI))
  rw [equal, show q.natDegree = p.natDegree from natDegree_map_eq_of_injective (f := e.toRingEquiv.toRingHom) e.injective p,
    show p.natDegree = (raw a b d n).natDegree from
      natDegree_map_eq_of_injective (IsFractionRing.injective D[X] (RatFunc D)) _]
  have high : (C (X^n) * ((plain a b d).map C)).natDegree = 7 := by
    rw [natDegree_C_mul (pow_ne_zero _ X_ne_zero), natDegree_map_eq_of_injective C_injective]
    unfold plain
    compute_degree!
  unfold raw
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [high, natDegree_X]; decide),high]


private theorem radical_root_degree {D M : Type*} [Field D] [Field M] [Algebra D M]
    (a b d : D) {t r x : M} (ht : Transcendental D t) (n : ℕ) (hn : 0 < n)
    (hr : r^n + algebraMap D M d = t) (hx : x^7 + algebraMap D M a*x^3 + algebraMap D M b*x^2 + t*x + 1 = 0) :
    (minpoly (IntermediateField.adjoin D ({r} : Set M)) x).natDegree = 7 := by
  have hs : Transcendental D r⁻¹ := by
    intro h
    exact ht (hr ▸ ((IsAlgebraic.inv_iff.mp h).pow n).add (isAlgebraic_algebraMap d))
  have hnz : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne', zero_add] at hr
    exact ht (hr ▸ isAlgebraic_algebraMap d)
  have scaled : r⁻¹ ^ n * (x^7 + algebraMap D M a*x^3 + algebraMap D M b*x^2 + algebraMap D M d*x + 1) + x = 0 := by
    rw [inv_pow]
    field_simp [pow_ne_zero n hnz]
    rw [← hr] at hx
    linear_combination hx
  have fields : IntermediateField.adjoin D ({r} : Set M) =
      IntermediateField.adjoin D ({r⁻¹} : Set M) := by
    apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr <;> apply Set.singleton_subset_iff.mpr
    · let A := IntermediateField.adjoin D ({r⁻¹} : Set M)
      change r ∈ A
      have hi : r⁻¹ ∈ A := IntermediateField.subset_adjoin D _ (Set.mem_singleton _)
      exact (inv_inv r) ▸ A.inv_mem hi
    · exact (IntermediateField.adjoin D {r}).inv_mem
        (IntermediateField.subset_adjoin D _ (Set.mem_singleton r))
  rw [fields]
  exact radical_degree a b d hs n hn scaled

private noncomputable abbrev pairField := IntermediateField.adjoin ℂ ({var 0,var 1} : Set L)
private noncomputable abbrev pairClosure := algebraicClosure pairField L
private noncomputable abbrev pencil (s : L) := IntermediateField.adjoin pairClosure ({s} : Set L)

private theorem first_mem : var 0 ∈ pairClosure :=
  pairClosure.algebraMap_mem (⟨var 0,IntermediateField.subset_adjoin ℂ _ (by simp)⟩ : pairField)

private theorem second_mem : var 1 ∈ pairClosure :=
  pairClosure.algebraMap_mem (⟨var 1,IntermediateField.subset_adjoin ℂ _ (by simp)⟩ : pairField)

private theorem pencil_seven (n : ℕ) (hn : 0 < n) (d : pairClosure) (s : L)
    (he : s^n + (d : L) = var 2) {x : L} (hx : IsRoot x) :
    (minpoly (pencil s) x).natDegree = 7 := by
  have ht : Transcendental pairField (var 2) := by
    intro h
    apply too_few (var 0) (var 1)
    intro i
    fin_cases i
    · exact mem_algebraicClosure_iff.mp first_mem
    · exact mem_algebraicClosure_iff.mp second_mem
    · exact h
  exact radical_root_degree (⟨var 0,first_mem⟩ : pairClosure) (⟨var 1,second_mem⟩ : pairClosure) d
    (ht.extendScalars pairClosure) n hn he hx

private theorem subfield_seven (n : ℕ) (hn : 0 < n) (d : pairClosure) (s : L)
    (he : s^n + (d : L) = var 2) (F : IntermediateField ℂ L) (hf : ∀ i, var i ∈ F)
    (sub : ∀ y ∈ F, y ∈ pencil s) {x : L} (hx : IsRoot x) :
    (minpoly F x).natDegree = 7 := by
  let j : F →+* pencil s :=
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
  have lo := natDegree_le_of_dvd (minpoly.dvd (pencil s) x van) (mon.map j).ne_zero
  rw [pencil_seven n hn d s he hx, mon.natDegree_map] at lo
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
  have incl : F ≤ (pencil (var 2)).restrictScalars ℂ := by
    apply IntermediateField.adjoin_le_iff.mpr (Set.range_subset_iff.mpr ?_)
    intro i
    fin_cases i
    · exact (pencil (var 2)).algebraMap_mem (⟨var 0,first_mem⟩ : pairClosure)
    · exact (pencil (var 2)).algebraMap_mem (⟨var 1,second_mem⟩ : pairClosure)
    · exact IntermediateField.subset_adjoin pairClosure _ (Set.mem_singleton _)
  have hd := subfield_seven 1 (by decide) 0 (var 2) (by simp) F hf (fun _ hy => incl hy) hx
  have hs := direct_degree F hf hx hu hv h
  omega

end HilbertInterpolation

open HilbertInterpolation OMA.R_wpc_hilbert_13_algebraic_R1_H2_R1

theorem OMA.solution : OMA.R_wpc_hilbert_13_algebraic_R1_H2_R1.H1 := by
  refine ⟨?_,fun _ hx => base_obstruction hx,fun n hn d s he F hF hsub _ hx =>
    subfield_seven n hn d s he F hF hsub hx⟩
  intro F hF x hx
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    exact direct_degree F hF hx hu hv h
  · exact direct_of_small_degree F (integral_root F hF hx)
