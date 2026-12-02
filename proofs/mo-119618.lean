import OMAStatements.S_mo_119618
import Mathlib

namespace W253x

def GG : Type := Multiplicative (ℕ → ZMod 2)

instance : Group GG := inferInstanceAs (Group (Multiplicative (ℕ → ZMod 2)))

abbrev topGG : TopologicalSpace GG := ⊥

def toK : GG → (ℕ → ZMod 2) := fun g => Multiplicative.toAdd g

def ofK : (ℕ → ZMod 2) → GG := fun v => Multiplicative.ofAdd v

lemma toK_mul (g h : GG) : toK (g * h) = toK g + toK h := rfl

lemma toK_ofK (v : ℕ → ZMod 2) : toK (ofK v) = v := rfl

def E : Submodule (ZMod 2) (ℕ → ZMod 2) where
  carrier := {v | ∃ N, ∀ i, N ≤ i → v i = 0}
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    exact ⟨max N M, fun i hi => by
      simp [hN i (le_trans (le_max_left _ _) hi), hM i (le_trans (le_max_right _ _) hi)]⟩
  zero_mem' := ⟨0, fun i _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨N, hN⟩
    exact ⟨N, fun i hi => by simp [hN i hi]⟩

lemma one_notMem : (fun _ => (1 : ZMod 2)) ∉ E := by
  rintro ⟨N, hN⟩
  exact (by decide : (1 : ZMod 2) ≠ 0) (hN N le_rfl)

noncomputable def uu : Circle := Circle.exp Real.pi

lemma uu_sq : uu * uu = 1 := by
  rw [uu, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]

lemma uu_ne : uu ≠ 1 := by
  intro h
  have := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [uu, Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at this
  norm_num at this

noncomputable def ψ0 (a : ZMod 2) : Circle := if a = 0 then 1 else uu

lemma ψ0_add (a b : ZMod 2) : ψ0 (a + b) = ψ0 a * ψ0 b := by
  fin_cases a <;> fin_cases b <;> simp [ψ0, uu_sq] <;> rfl

end W253x

open W253x in
theorem OMA.solution : type_of% @OMA.S_mo_119618.main := by
  let _ : TopologicalSpace GG := topGG
  have _ : DiscreteTopology GG := ⟨rfl⟩
  refine ⟨GG, inferInstance, topGG, inferInstance, ?_⟩
  have hc : Continuous toK := continuous_of_discreteTopology
  set φ : StoneCech GG → (ℕ → ZMod 2) := stoneCechExtend hc with hφ
  have φc : Continuous φ := continuous_stoneCechExtend hc
  have φu : ∀ g, φ (stoneCechUnit g) = toK g := fun g => stoneCechExtend_stoneCechUnit hc g
  have hleft : ∀ g y, φ (OMA.S_mo_119618.leftMul g y) = toK g + φ y := by
    intro g
    have := (denseRange_stoneCechUnit (α := GG)).equalizer
      (g := fun y => φ (OMA.S_mo_119618.leftMul g y)) (h := fun y => toK g + φ y)
      (φc.comp (continuous_stoneCechExtend _)) (continuous_const.add φc) (by
        funext h
        simp only [Function.comp_apply, OMA.S_mo_119618.leftMul, stoneCechExtend_stoneCechUnit, φu]
        rfl)
    exact fun y => congrFun this y
  have hmul : ∀ x y, φ (OMA.S_mo_119618.stoneCechMul x y) = φ x + φ y := by
    intro x y
    have := (denseRange_stoneCechUnit (α := GG)).equalizer
      (g := fun x => φ (OMA.S_mo_119618.stoneCechMul x y)) (h := fun x => φ x + φ y)
      (φc.comp (continuous_stoneCechExtend _)) (φc.add continuous_const) (by
        funext g
        simp only [Function.comp_apply, OMA.S_mo_119618.stoneCechMul, stoneCechExtend_stoneCechUnit,
          hleft, φu])
    exact congrFun this x
  obtain ⟨ℓ, hℓ1, hℓE⟩ := E.exists_dual_map_eq_bot_of_notMem one_notMem inferInstance
  have hℓ0 : ∀ v ∈ E, ℓ v = 0 := by
    intro v hv
    have : ℓ v ∈ E.map ℓ := Submodule.mem_map_of_mem hv
    rw [hℓE] at this
    simpa using this
  let ψ : (ℕ → ZMod 2) → Circle := fun v => ψ0 (ℓ v)
  refine ⟨fun x => ψ (φ x), ?_, ?_⟩
  · intro x y
    simp only [ψ, hmul, map_add, ψ0_add]
  · intro hcont
    have hsurj : Function.Surjective φ := fun v => ⟨stoneCechUnit (ofK v), by rw [φu, toK_ofK]⟩
    have hq := Topology.IsQuotientMap.of_surjective_continuous hsurj φc
    have ψc : Continuous ψ := hq.continuous_iff.mpr hcont
    let v : ℕ → (ℕ → ZMod 2) := fun n i => if i ≤ n then 1 else 0
    have hv : Filter.Tendsto v Filter.atTop (nhds (fun _ => 1)) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_const_nhds.congr'
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      exact ⟨i, fun n hn => by simp [v, hn]⟩
    have h1 := (ψc.tendsto _).comp hv
    have h2 : (ψ ∘ v) = fun _ => 1 := by
      funext n
      have : v n ∈ E := ⟨n + 1, fun i hi => by simp [v]; omega⟩
      simp [ψ, ψ0, hℓ0 _ this]
    rw [h2] at h1
    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
    simp only [ψ, ψ0, hℓ1, if_false] at h3
    exact uu_ne h3
