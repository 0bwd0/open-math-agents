import OMAStatements.S_mo_330178
import Mathlib

namespace OMA.P330178

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

universe u

abbrev Chain3 : Type u := Topology.WithLowerSet (ULift.{u} (Fin 3))

def pt (i : Fin 3) : Chain3 := WithLowerSet.toLowerSet (ULift.up i)

def ptEquiv : Fin 3 ≃ Chain3 := Equiv.ulift.symm.trans WithLowerSet.toLowerSet

lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  match k with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

lemma exists_pt (x : Chain3) : ∃ k : Fin 3, x = pt k :=
  ⟨(WithLowerSet.ofLowerSet x).down, rfl⟩

instance : Finite Chain3 := Finite.of_equiv (Fin 3) ptEquiv

instance : T0Space Chain3 := ⟨by
  intro x y h
  have h1 : WithLowerSet.ofLowerSet x ≤ WithLowerSet.ofLowerSet y :=
    WithLowerSet.ofLowerSet_le_ofLowerSet.mpr h.le
  have h2 : WithLowerSet.ofLowerSet y ≤ WithLowerSet.ofLowerSet x :=
    WithLowerSet.ofLowerSet_le_ofLowerSet.mpr h.ge
  exact WithLowerSet.ofLowerSet.injective (le_antisymm h1 h2)⟩

instance : QuasiSober Chain3 := ⟨by
  intro S hIrr hClosed
  have hUpper : IsUpperSet S := (IsLowerSet.isClosed_iff_isUpper (s := S)).mp hClosed
  by_cases h0 : pt 0 ∈ S
  · refine ⟨pt 0, ?_⟩
    rw [IsGenericPoint, IsLowerSet.closure_singleton]
    refine Set.Subset.antisymm ?_ ?_
    · intro x _
      have hle : pt 0 ≤ x := Fin.zero_le (WithLowerSet.ofLowerSet x).down
      exact hUpper hle h0
    · intro x _
      exact Fin.zero_le (WithLowerSet.ofLowerSet x).down
  · by_cases h1 : pt 1 ∈ S
    · refine ⟨pt 1, ?_⟩
      rw [IsGenericPoint, IsLowerSet.closure_singleton]
      refine Set.Subset.antisymm (fun x hx => hUpper hx h1) (fun x hx => ?_)
      obtain ⟨k, rfl⟩ := exists_pt x
      rcases fin3_cases k with rfl | rfl | rfl
      · exact (h0 hx).elim
      · exact (le_rfl : (1 : Fin 3) ≤ 1)
      · exact (by decide : (1 : Fin 3) ≤ 2)
    · obtain ⟨x, hx⟩ := hIrr.nonempty
      have hx2 : x = pt 2 := by
        obtain ⟨k, rfl⟩ := exists_pt x
        rcases fin3_cases k with rfl | rfl | rfl
        · exact (h0 hx).elim
        · exact (h1 hx).elim
        · rfl
      rw [hx2] at hx
      refine ⟨pt 2, ?_⟩
      rw [IsGenericPoint, IsLowerSet.closure_singleton]
      refine Set.Subset.antisymm (fun y hy => hUpper hy hx) (fun y hy => ?_)
      obtain ⟨k, rfl⟩ := exists_pt y
      rcases fin3_cases k with rfl | rfl | rfl
      · exact (h0 hy).elim
      · exact (h1 hy).elim
      · exact (le_rfl : (2 : Fin 3) ≤ 2)⟩

instance : SpectralSpace Chain3 where

noncomputable def chain3Obj : OMA.S_mo_330178.SpectralObject.{u} where
  space := TopCat.of Chain3
  noetherian := inferInstance
  spectral := inferInstance

theorem key : ¬ ∃ G : OMA.S_mo_330178.SpectralObject.{u} ⥤ OMA.S_mo_330178.AffineObject.{u},
    G ⋙ OMA.S_mo_330178.underlying = OMA.S_mo_330178.inclusion := by
  rintro ⟨G, hG⟩
  have hObj : Scheme.forgetToTop.obj (G.obj chain3Obj).scheme = TopCat.of Chain3 :=
    Functor.congr_obj hG chain3Obj
  obtain ⟨R, hNoeth, ⟨isoS⟩⟩ := (G.obj chain3Obj).presentation
  let isoTop : TopCat.of Chain3 ≅ Scheme.forgetToTop.obj (Spec R) :=
    (eqToIso hObj.symm).trans (Scheme.forgetToTop.mapIso isoS)
  let hHomeo : Chain3 ≃ₜ PrimeSpectrum R := TopCat.homeoOfIso isoTop
  let e : Fin 3 ≃ PrimeSpectrum R := ptEquiv.trans hHomeo.toEquiv
  have he_le : ∀ i j : Fin 3, e i ≤ e j ↔ i ≤ j := by
    intro i j
    rw [PrimeSpectrum.le_iff_specializes]
    change hHomeo (pt i) ⤳ hHomeo (pt j) ↔ i ≤ j
    rw [hHomeo.isInducing.specializes_iff]
    exact WithLowerSet.toLowerSet_specializes_toLowerSet (a := ULift.up i) (b := ULift.up j)
  have he_lt : ∀ i j : Fin 3, e i < e j ↔ i < j := by
    intro i j
    simp only [lt_iff_le_not_ge, he_le]
  have hp01 : (e 0).asIdeal < (e 1).asIdeal := (he_lt 0 1).mpr (by decide)
  have hp12 : (e 1).asIdeal < (e 2).asIdeal := (he_lt 1 2).mpr (by decide)
  obtain ⟨x, hx2, hx1⟩ := SetLike.not_le_iff_exists.mp hp12.not_ge
  have hp2_min : (e 2).asIdeal ∈ (Ideal.span ({x} : Set R)).minimalPrimes := by
    refine ⟨⟨(e 2).isPrime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx2)⟩, ?_⟩
    intro q ⟨hqPrime, hxq⟩ _
    have hxq' : x ∈ q := hxq (Ideal.subset_span (Set.mem_singleton x))
    obtain ⟨k, hek⟩ : ∃ k : Fin 3, (e k).asIdeal = q :=
      ⟨e.symm ⟨q, hqPrime⟩, congr_arg PrimeSpectrum.asIdeal (e.apply_symm_apply ⟨q, hqPrime⟩)⟩
    rw [← hek] at hxq' ⊢
    rcases fin3_cases k with rfl | rfl | rfl
    · exact (hx1 (hp01.le hxq')).elim
    · exact (hx1 hxq').elim
    · exact le_rfl
  have : IsNoetherianRing R := hNoeth
  have hle1 : (e 2).asIdeal.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes
      (Ideal.span ({x} : Set R)) (e 2).asIdeal hp2_min
  have hlt01 : (e 0).asIdeal.height < (e 1).asIdeal.height :=
    Ideal.height_strict_mono_of_isPrime_of_isPrime hp01
  have hlt12 : (e 1).asIdeal.height < (e 2).asIdeal.height :=
    Ideal.height_strict_mono_of_isPrime_of_isPrime hp12
  have heq0 : (e 1).asIdeal.height = 0 := Order.lt_one_iff.mp (hlt12.trans_le hle1)
  rw [heq0] at hlt01
  exact not_lt_of_ge zero_le hlt01

end OMA.P330178

theorem OMA.solution : type_of% @OMA.S_mo_330178.main := by
  exact OMA.P330178.key
