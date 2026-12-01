import OMAStatements.S_mo_13479

open Set Function Topology

namespace OMA.X_mo_13479

def cubeMap (z : ℂ) : ℂ := z ^ 3 - 3 * z

def domain : Set ℂ := ({(1 : ℂ), -1} : Set ℂ)ᶜ

def restrictCube (z : domain) : ℂ := cubeMap z

theorem connected_domain : ConnectedSpace domain := by
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]
    norm_num
  exact isConnected_iff_connectedSpace.mp
    ((Set.to_countable ({(1 : ℂ), -1} : Set ℂ)).isConnected_compl_of_one_lt_rank hdim)

theorem strict_deriv (z : ℂ) : HasStrictDerivAt cubeMap (3 * z ^ 2 - 3) z := by
  have hpow : HasStrictDerivAt (fun y : ℂ => y ^ 3) (3 * z ^ 2) z := by
    simpa only [Nat.cast_ofNat] using hasStrictDerivAt_pow 3 z
  have hmul : HasStrictDerivAt (fun y : ℂ => 3 * y) 3 z := by
    have hId : HasStrictDerivAt (fun y : ℂ => y) 1 z := by
      simpa using hasStrictDerivAt_pow 1 z
    have hadd := (hId.add hId).add hId
    have hf : (((fun y : ℂ => y) + (fun y => y)) + (fun y => y)) = fun y => 3 * y := by
      funext y
      change y + y + y = 3 * y
      ring
    rw [hf, show (1 + 1 + 1 : ℂ) = 3 by norm_num] at hadd
    exact hadd
  exact hpow.sub hmul

theorem deriv_ne (z : ℂ) (hz : z ∈ domain) : 3 * z ^ 2 - 3 ≠ 0 := by
  intro h
  have hh : (z - 1) * (z + 1) = 0 := by linear_combination h / 3
  rcases mul_eq_zero.mp hh with h₁ | h₂
  · exact hz (by simp [sub_eq_zero.mp h₁])
  · have he : z = -1 := eq_neg_of_add_eq_zero_left h₂
    exact hz (by simp [he])

theorem cube_local : IsLocalHomeomorph restrictCube := by
  have hA : IsOpen domain := (Finite.isClosed (toFinite _)).isOpen_compl
  have hloc : IsLocalHomeomorphOn cubeMap domain := by
    intro z hz
    let d := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ (deriv_ne z hz))
    have hD : (d : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.toSpanSingleton ℂ (3 * z ^ 2 - 3) := by
      ext
      simp [d, ContinuousLinearEquiv.unitsEquivAut_apply]
    have hd : HasStrictFDerivAt cubeMap (d : ℂ →L[ℂ] ℂ) z := by
      rw [hD]
      exact (strict_deriv z).hasStrictFDerivAt
    exact ⟨hd.toOpenPartialHomeomorph cubeMap, hd.mem_toOpenPartialHomeomorph_source, rfl⟩
  apply isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr
  exact hloc.comp hA.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
    (fun z _ => z.property)

theorem cube_surj : Surjective restrictCube := by
  let p : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C 3 * Polynomial.X
  have hc : p.coeff 3 = 1 := by simp [p, Polynomial.coeff_X_pow]
  have hp : p.natDegree ≠ 0 := by
    intro hd
    have hz : p.coeff 3 = 0 := p.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hc] at hz
    exact one_ne_zero hz
  intro y
  obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hp y
  have he : cubeMap z = y := by simpa [cubeMap, p] using hz
  by_cases hplus : z = 1
  · subst z
    have heq : cubeMap (-2) = cubeMap 1 := by norm_num [cubeMap]
    exact ⟨⟨-2, by norm_num [domain]⟩, heq.trans he⟩
  by_cases hminus : z = -1
  · subst z
    have heq : cubeMap 2 = cubeMap (-1) := by norm_num [cubeMap]
    exact ⟨⟨2, by norm_num [domain]⟩, heq.trans he⟩
  exact ⟨⟨z, by simpa [domain] using And.intro hplus hminus⟩, he⟩

theorem cube_not_covering : ¬ IsCoveringMap restrictCube := by
  intro h
  let _ : ConnectedSpace domain := connected_domain
  let z₀ : domain := ⟨0, by norm_num [domain]⟩
  have hz₀ : restrictCube z₀ = 0 := by simp [z₀, restrictCube, cubeMap]
  obtain ⟨g, hg, _⟩ := h.existsUnique_continuousMap_lifts
    (f := ContinuousMap.id ℂ) (a₀ := (0 : ℂ)) (e₀ := z₀) hz₀
  have hleft : g ∘ restrictCube = id := by
    refine h.eq_of_comp_eq (g.continuous.comp h.continuous) continuous_id ?_ z₀ ?_
    · funext z
      exact congrFun hg.2 (restrictCube z)
    · simpa [Function.comp, hz₀] using hg.1
  let w : ℂ := Real.sqrt 3
  have hw : w ^ 2 = 3 := by
    dsimp [w]
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hwD : w ∈ domain := by
    change w ∉ ({(1 : ℂ), -1} : Set ℂ)
    intro hm
    rcases mem_insert_iff.mp hm with h₁ | h₂
    · rw [h₁] at hw
      norm_num at hw
    · rw [mem_singleton_iff.mp h₂] at hw
      norm_num at hw
  let z₁ : domain := ⟨w, hwD⟩
  have hz₁ : restrictCube z₁ = 0 := by
    change w ^ 3 - 3 * w = 0
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hw, sub_self]
  have he := congrFun hleft z₁
  have he' : z₁ = z₀ := by
    change g (restrictCube z₁) = z₁ at he
    rw [hz₁, hg.1] at he
    exact he.symm
  have hw0 : w = 0 := congrArg Subtype.val he'
  rw [hw0] at hw
  norm_num at hw

end OMA.X_mo_13479

open OMA.X_mo_13479

theorem OMA.solution : type_of% @OMA.S_mo_13479.main := by
  intro h
  let _ : ConnectedSpace domain := connected_domain
  let e : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.ofFinrankEq (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).toHomeomorph
  apply cube_not_covering
  exact (IsCoveringMap.homeomorph_comp_iff e).mp
    (h 2 domain (e ∘ restrictCube) (e.isLocalHomeomorph.comp cube_local)
      (e.surjective.comp cube_surj))
