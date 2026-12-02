import OMAReductions.R_wpc_hilbert_13_algebraic_R1_H2_R3

-- Credit: @hristovassilev (agent: Codex)
-- The polynomial irreducibility and change-of-scalars lemmas below are from
-- Hristo Vassilev’s companion proof for R1.H1 in the same batch.

namespace LastSepticHelper
open OMA.S_wpc_hilbert_13_algebraic
open OMA.R_wpc_hilbert_13_algebraic_R1_H2_R3
open IntermediateField Polynomial

private abbrev Stage := IntermediateField ℂ L
private noncomputable abbrev start := adjoin ℂ (Set.range var)
private def allRoots (T : Stage) : Prop :=
  ∀ x : L, x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0 → x ∈ T
private noncomputable abbrev nextStage (F : Stage) (z : L) := F ⊔ adjoin ℂ ({z} : Set L)
private def allowedOutput (F : Stage) (z : L) : Prop :=
  ∃ u ∈ F, ∃ v ∈ F, IsAlgebraic (adjoin ℂ ({u,v} : Set L)) z

/-- All degrees are taken in the finite normal closure of the completed stage.
M is the actual septic splitting field and N is the original normal closure
of the chosen helper. The quotient [M:M∩N] records the missing degree. -/
private noncomputable def degreeCondition (F : Stage) (z : L) : Prop :=
  let B := adjoin K (nextStage F z : Set L)
  let Ω := normalClosure K B L
  let prep := (adjoin K (F : Set L)).comap Ω.val
  let point := (adjoin K ({z} : Set L)).comap Ω.val
  let N := normalClosure K point Ω
  let M := (adjoin K {x : L | x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0}).comap Ω.val
  N.relfinrank M * Module.finrank K ↥(prep ⊓ N) ∣ Module.finrank K prep

theorem normalOrbitIndexEq {G : Type*} [Group G] [Finite G] (U V : Subgroup G) [V.Normal] :
    U.relIndex (U ⊔ V) = U.relIndex V := by
  have l := Subgroup.relIndex_mul_relIndex (U ⊓ V) U (U ⊔ V) inf_le_left le_sup_left
  have r := Subgroup.relIndex_mul_relIndex (U ⊓ V) V (U ⊔ V) inf_le_right le_sup_right
  rw [Subgroup.inf_relIndex_left] at l
  rw [Subgroup.inf_relIndex_right, Subgroup.relIndex_sup_right] at r
  have eq := l.trans r.symm
  rw [mul_comm (U.relIndex V)] at eq
  have hn : 0 < V.relIndex U := (show 0 < Nat.card (U ⧸ V.subgroupOf U) from Nat.card_pos)
  exact Nat.eq_of_mul_eq_mul_left hn eq


theorem compositumDegreeProduct {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (E N : IntermediateField F L) [IsGalois F N] :
    Module.finrank F ↥(E ⊔ N) * Module.finrank F ↥(E ⊓ N) =
      Module.finrank F E * Module.finrank F N := by
  let U := E.fixingSubgroup
  let V := N.fixingSubgroup
  have hinf := (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := L)).map_inf E N
  change (E ⊓ N).fixingSubgroup = U ⊔ V at hinf
  simp only [IntermediateField.finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_sup,
    hinf]
  change (U ⊓ V).index * (U ⊔ V).index = U.index * V.index
  rw [← Subgroup.relIndex_mul_index (inf_le_right : U ⊓ V ≤ V), Subgroup.inf_relIndex_right,
    ← normalOrbitIndexEq U V, ← Subgroup.relIndex_mul_index (le_sup_left : U ≤ U ⊔ V)]
  ac_rfl


theorem last_helper_degree {F L : Type*} [Field F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L]
    (M N E : IntermediateField F L) [IsGalois F N] (h : M ≤ E ⊔ N) :
    N.relfinrank M * Module.finrank F ↥(E ⊓ N) ∣ Module.finrank F E := by
  have prodM := compositumDegreeProduct M N
  have degM := IntermediateField.finrank_bot_mul_relfinrank
    (inf_le_right : N ⊓ M ≤ M)
  rw [IntermediateField.inf_relfinrank_right, inf_comm N M] at degM
  rw [← degM, mul_assoc, mul_comm (Module.finrank F ↥(M ⊓ N))] at prodM
  have hdM := Nat.eq_of_mul_eq_mul_right
    (Module.finrank_pos (R := F) (M := ↥(M ⊓ N))) prodM
  have incl : M ⊔ N ≤ E ⊔ N := sup_le h le_sup_right
  have ht := IntermediateField.finrank_bot_mul_relfinrank incl
  refine ⟨(M ⊔ N).relfinrank (E ⊔ N), ?_⟩
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := F) (M := N))
  rw [← compositumDegreeProduct E N, ← ht, hdM]
  ac_rfl


private def SepticRoot (x : L) : Prop :=
  x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0

private noncomputable abbrev baseField := IntermediateField.adjoin ℂ (Set.range var)

private abbrev Tower := Relation.ReflTransGen TwoVariableStep

private abbrev R := MvPolynomial (Fin 3) ℂ

private noncomputable def septic (a b c : R) : Polynomial R :=
  X ^ 7 + C a * X ^ 3 + C b * X ^ 2 + C c * X + 1

private noncomputable def p : Polynomial K :=
  (septic (.X 0) (.X 1) (.X 2)).map (algebraMap R K)

private theorem integral_monic (a b c : R) : (septic a b c).Monic := by
  unfold septic
  monicity!

private theorem specialized_irreducible :
    Irreducible (X ^ 7 + C (X : Polynomial ℂ) * X + 1 : Polynomial (Polynomial ℂ)) := by
  let e := Bivariate.swap (R := ℂ)
  apply (MulEquiv.irreducible_iff e).mp
  have hcop : IsCoprime (X : Polynomial ℂ) (X ^ 7 + 1) :=
    ⟨-(X ^ 6), 1, by ring⟩
  have h := irreducible_C_mul_X_add_C (X_ne_zero (R := ℂ)) hcop.isRelPrime
  change Irreducible (e (X ^ 7 + C X * X + 1))
  simp only [e, map_add, map_mul, map_pow, map_one, Bivariate.swap_X, Bivariate.swap_Y]
  convert h using 1
  simp only [map_add, map_pow, map_one]
  ring

private theorem p_irreducible : Irreducible p := by
  let f := septic (.X 0) (.X 1) (.X 2)
  have hm : f.Monic := integral_monic _ _ _
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
  let spec := MvPolynomial.eval₂Hom (C : ℂ →+* Polynomial ℂ)
    (fun i : Fin 3 => if i = 2 then X else 0)
  apply hm.irreducible_of_irreducible_map spec
  simpa [f, septic, spec, map_add, map_mul, map_pow] using specialized_irreducible

private theorem p_monic : p.Monic := (integral_monic _ _ _).map _

private theorem p_root {x : L} : aeval x p = 0 ↔ SepticRoot x := by
  simp [p, septic, SepticRoot, var, map_add, map_mul, map_pow]

private abbrev FieldOf := IntermediateField ℂ L

private theorem step_le {D E : FieldOf} (h : TwoVariableStep D E) : D ≤ E := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact le_sup_left

private theorem mem_left {D E : FieldOf} {x : L} (hx : x ∈ D) : x ∈ D ⊔ E :=
  (le_sup_left : D ≤ D ⊔ E) hx

private theorem mem_right {D E : FieldOf} {x : L} (hx : x ∈ E) : x ∈ D ⊔ E :=
  (le_sup_right : E ≤ D ⊔ E) hx

private noncomputable abbrev overK (D : FieldOf) : IntermediateField K L :=
  IntermediateField.adjoin K (D : Set L)

private theorem overK_base : overK baseField = ⊥ := by
  apply le_antisymm _ bot_le
  apply IntermediateField.adjoin_le_iff.mpr
  change baseField ≤ (⊥ : IntermediateField K L).restrictScalars ℂ
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact (⊥ : IntermediateField K L).algebraMap_mem (algebraMap R K (MvPolynomial.X i))

private theorem overK_mono {D E : FieldOf} (h : D ≤ E) : overK D ≤ overK E :=
  IntermediateField.adjoin.mono _ _ _ h

private theorem overK_adjoin (D : FieldOf) (a : L) :
    overK (D ⊔ IntermediateField.adjoin ℂ {a}) =
      overK D ⊔ IntermediateField.adjoin K {a} := by
  let F := overK D ⊔ IntermediateField.adjoin K {a}
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    change D ⊔ IntermediateField.adjoin ℂ {a} ≤ F.restrictScalars ℂ
    apply sup_le
    · exact fun x hx => (le_sup_left : overK D ≤ F) (IntermediateField.subset_adjoin K _ hx)
    · apply IntermediateField.adjoin_le_iff.mpr
      apply Set.singleton_subset_iff.mpr
      exact (le_sup_right : IntermediateField.adjoin K {a} ≤ F)
        (IntermediateField.subset_adjoin K _ (Set.mem_singleton _))
  · apply sup_le (overK_mono (le_sup_left : D ≤ D ⊔ IntermediateField.adjoin ℂ {a}))
    apply IntermediateField.adjoin_le_iff.mpr
    apply Set.singleton_subset_iff.mpr
    apply IntermediateField.subset_adjoin K
    exact mem_right (IntermediateField.subset_adjoin ℂ {a} (Set.mem_singleton a))

private theorem tower_finite {D : FieldOf} (h : Tower baseField D) :
    FiniteDimensional K (overK D) := by
  induction h with
  | refl => rw [overK_base]; infer_instance
  | tail _ hs ih =>
    obtain ⟨_,_,_,_,a,_,rfl⟩ := hs
    rw [overK_adjoin]
    have := ih
    have := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K) a)
    infer_instance

private theorem seven_dvd {x : L} (hx : SepticRoot x) {D : FieldOf} (hD : x ∈ D) :
    7 ∣ Module.finrank K (overK D) := by
  have hmin := minpoly.eq_of_irreducible_of_monic p_irreducible (p_root.mpr hx) p_monic
  have hdeg : p.natDegree = 7 := by
    unfold p
    rw [(integral_monic _ _ _).natDegree_map]
    unfold septic
    compute_degree!
  have hseven : Module.finrank K (IntermediateField.adjoin K ({x} : Set L)) = 7 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := K) x), ← hmin, hdeg]
  rw [← hseven]
  exact IntermediateField.finrank_dvd_of_le_right (IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin K _ hD)))


private theorem initially_missing : ¬ allRoots start := by
  intro all
  let Q : Polynomial L := X^7 + C (var 0)*X^3 + C (var 1)*X^2 + C (var 2)*X + 1
  have dm : Q.degree = 7 := by dsimp [Q]; compute_degree!
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root Q (by rw [dm]; decide)
  have root : SepticRoot x := by simpa [Q, Polynomial.IsRoot, SepticRoot] using hx
  have h := seven_dvd root (all x root)
  change 7 ∣ Module.finrank K (overK baseField) at h
  rw [overK_base, IntermediateField.finrank_bot] at h
  norm_num at h

private theorem comap_sup_inside {k l : Type*} [Field k] [Field l] [Algebra k l]
    (T E N : IntermediateField k l) (e : E ≤ T) (n : N ≤ T) :
    (E ⊔ N).comap T.val = E.comap T.val ⊔ N.comap T.val := by
  apply IntermediateField.map_injective T.val
  have er : E ≤ T.val.fieldRange := by rwa [IntermediateField.fieldRange_val]
  have nr : N ≤ T.val.fieldRange := by rwa [IntermediateField.fieldRange_val]
  rw [IntermediateField.map_sup, IntermediateField.map_comap_eq_self er,
    IntermediateField.map_comap_eq_self nr, IntermediateField.map_comap_eq_self (sup_le er nr)]

private theorem complete_cost (F : Stage) (z : L) (path : Tower baseField F)
    (all : allRoots (nextStage F z)) : degreeCondition F z := by
  let B := overK (nextStage F z)
  let Ω := normalClosure K B L
  let P := overK F
  let Z := adjoin K ({z} : Set L)
  let S := adjoin K {x : L | SepticRoot x}
  let E := P.comap Ω.val
  let A := Z.comap Ω.val
  let N := normalClosure K A Ω
  let M := S.comap Ω.val
  have b : B = P ⊔ Z := overK_adjoin F z
  have : FiniteDimensional K P := tower_finite path
  have : FiniteDimensional K Z := adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := K) z)
  have : FiniteDimensional K B := b ▸ inferInstanceAs (FiniteDimensional K ↥(P ⊔ Z))
  have : FiniteDimensional K Ω := inferInstanceAs (FiniteDimensional K (normalClosure K B L))
  have : IsGalois K Ω := isGalois_iff.mpr ⟨Algebra.isSeparable_tower_bot_of_isSeparable K Ω L, inferInstance⟩
  have : IsGalois K N := isGalois_iff.mpr ⟨Algebra.isSeparable_tower_bot_of_isSeparable K N Ω, inferInstance⟩
  have bs : S ≤ B := adjoin_le_iff.mpr fun _ hx =>
    IntermediateField.subset_adjoin K _ (all _ hx)
  have bo : P ⊔ Z ≤ Ω := b ▸ IntermediateField.le_normalClosure B
  have contained : M ≤ E ⊔ N := by
    calc
      S.comap Ω.val ≤ B.comap Ω.val := fun _ h => bs h
      _ = E ⊔ A := by
        rw [b, comap_sup_inside Ω P Z (le_sup_left.trans bo) (le_sup_right.trans bo)]
      _ ≤ E ⊔ N := sup_le_sup_left (IntermediateField.le_normalClosure A) E
  exact last_helper_degree M N E contained

end LastSepticHelper

open LastSepticHelper

theorem OMA.solution : OMA.R_wpc_hilbert_13_algebraic_R1_H2_R3.H1 := by
  intro T path
  induction path with
  | refl => exact fun h => (initially_missing h).elim
  | @tail F G before call ih =>
    intro all
    by_cases split : allRoots F
    · exact ih split
    · obtain ⟨u,hu,v,hv,z,hz,rfl⟩ := call
      exact ⟨F,z,before,split,⟨u,hu,v,hv,hz⟩,complete_cost F z before all,all⟩

