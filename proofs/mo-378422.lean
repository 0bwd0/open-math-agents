import OMAStatements.S_mo_378422

/-!
# Proof of MathOverflow #378422

We take `A = C₀(Unit ⊕ ℝ, ℂ)`, the commutative non-unital C*-algebra of continuous complex-valued
functions vanishing at infinity on `Unit ⊕ ℝ`.

1. Every idempotent `p` in `A` takes values in `{0, 1}`. On `Sum.inr ℝ`, since `ℝ` is connected
   and `p` vanishes at infinity while `ℝ` is unbounded, `p` must vanish identically on `Sum.inr ℝ`.
2. Hence the only nonzero self-adjoint idempotent is `p₀ = Sum.elim 1 0`. Taking a compactly
   supported bump function on `Sum.inr [-1, 1]` shows `p₀` is not a unit, so `P = {p₀}` is a
   singleton, hence nonempty, compact, and connected.
3. Since `A` is commutative while `M₂(ℂ)` is noncommutative, `A` is not isomorphic to `M₂(ℂ)`.
-/

namespace OMA.P378422

open ZeroAtInfty Filter Topology

abbrev X : Type := Unit ⊕ ℝ
abbrev A : Type := C₀(X, ℂ)

noncomputable def p₀ : A where
  toFun := Sum.elim (fun _ => (1 : ℂ)) (fun _ => (0 : ℂ))
  continuous_toFun := Continuous.sumElim continuous_const continuous_const
  zero_at_infty' := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.mem_cocompact.2 ⟨{Sum.inl ()}, isCompact_singleton, Set.Subset.rfl⟩] with z hz
    cases z with
    | inl u =>
      cases u
      exact absurd rfl hz
    | inr _ => rfl

noncomputable def bump : A where
  toFun := Sum.elim (fun _ => (0 : ℂ)) (fun y => ((max (1 - |y|) 0 : ℝ) : ℂ))
  continuous_toFun := Continuous.sumElim continuous_const
    (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_abs).max continuous_const))
  zero_at_infty' := by
    refine tendsto_const_nhds.congr' ?_
    have hK : IsCompact (Sum.inr '' Set.Icc (-1 : ℝ) 1 : Set X) :=
      isCompact_Icc.image continuous_inr
    filter_upwards [Filter.mem_cocompact.2 ⟨_, hK, Set.Subset.rfl⟩] with z hz
    cases z with
    | inl _ => rfl
    | inr y =>
      have hy : y ∉ Set.Icc (-1 : ℝ) 1 := fun h => hz ⟨y, h, rfl⟩
      simp only [Set.mem_Icc, not_and, not_le] at hy
      have hnonpos : 1 - |y| ≤ 0 := by
        by_cases h0 : -1 ≤ y
        · have := hy h0
          rw [abs_of_nonneg (by linarith)]
          linarith
        · push Not at h0
          rw [abs_of_neg (by linarith)]
          linarith
      simp [max_eq_right hnonpos]

lemma p₀_mem :
    let P : Set A := {p | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
      ¬ (∀ a : A, p * a = a ∧ a * p = a)}
    p₀ ∈ P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext z
    cases z <;> simp [p₀]
  · ext z
    cases z <;> simp [p₀]
  · intro h
    have hz := DFunLike.congr_fun h (Sum.inl ())
    simp [p₀] at hz
  · intro h
    have hz := DFunLike.congr_fun (h bump).1 (Sum.inr 0)
    simp [p₀, bump] at hz

lemma eq_p₀_of_mem {p : A}
    (hp : IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧ ¬ (∀ a : A, p * a = a ∧ a * p = a)) :
    p = p₀ := by
  have hidem : ∀ z : X, p z = 0 ∨ p z = 1 := by
    intro z
    have hmul := DFunLike.congr_fun hp.2.1 z
    rw [ZeroAtInftyContinuousMap.mul_apply] at hmul
    have hsub : p z * (p z - 1) = 0 := by linear_combination hmul
    rcases mul_eq_zero.1 hsub with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.1 h1)
  have hinr : ∀ y : ℝ, p (Sum.inr y) = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨y₀, hy₀⟩ := hne
    have hy₀1 : p (Sum.inr y₀) = 1 := (hidem (Sum.inr y₀)).resolve_left hy₀
    let S : Set ℝ := {y : ℝ | p (Sum.inr y) = 1}
    have hcont : Continuous (fun y : ℝ => p (Sum.inr y)) := p.continuous.comp continuous_inr
    have hclosed : IsClosed S := isClosed_singleton.preimage hcont
    have hopen : IsOpen S := by
      have hSeq : S = (fun y : ℝ => p (Sum.inr y)) ⁻¹' ({(0 : ℂ)}ᶜ) := by
        ext y
        simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        rcases hidem (Sum.inr y) with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hSeq]
      exact isClosed_singleton.isOpen_compl.preimage hcont
    have hclopen : IsClopen S := ⟨hclosed, hopen⟩
    rcases isClopen_iff.1 hclopen with hempty | huniv
    · have : y₀ ∈ S := hy₀1
      rw [hempty] at this
      exact this
    · have hall : ∀ y : ℝ, p (Sum.inr y) = 1 := fun y => by
        change y ∈ S
        rw [huniv]
        trivial
      have htend := Metric.tendsto_nhds.1 p.zero_at_infty' (1 / 2) (by norm_num)
      obtain ⟨K, hK, hKb⟩ := Filter.mem_cocompact.1 htend
      let proj : X → ℝ := Sum.elim (fun _ => 0) id
      have hS_compact : IsCompact (proj '' K) :=
        hK.image (continuous_const.sumElim continuous_id)
      obtain ⟨R, hR⟩ := hS_compact.isBounded.subset_closedBall 0
      let y : ℝ := max R 0 + 1
      have hy_notK : Sum.inr y ∉ K := by
        intro hyK
        have hy_ball := hR ⟨Sum.inr y, hyK, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, proj,
          Sum.elim_inr, id_eq] at hy_ball
        have hy_pos : 0 ≤ y := by positivity
        rw [abs_of_nonneg hy_pos] at hy_ball
        linarith [le_max_left R 0]
      have hdist : dist (p (Sum.inr y)) 0 < 1 / 2 := hKb hy_notK
      rw [hall y, dist_zero_right, norm_one] at hdist
      norm_num at hdist
  have hinl : p (Sum.inl ()) = 1 := by
    by_contra h1
    have h0 : p (Sum.inl ()) = 0 := (hidem (Sum.inl ())).resolve_right h1
    apply hp.2.2.1
    ext z
    cases z with
    | inl u =>
      cases u
      exact h0
    | inr y => exact hinr y
  ext z
  cases z with
  | inl u =>
    cases u
    simpa [p₀] using hinl
  | inr y =>
    simpa [p₀] using hinr y

end OMA.P378422

theorem OMA.solution : type_of% @OMA.S_mo_378422.main := by
  refine ⟨OMA.P378422.A, inferInstance, ?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    let E01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let E10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    obtain ⟨a, ha⟩ := hf.2 E01
    obtain ⟨b, hb⟩ := hf.2 E10
    have hcomm : a * b = b * a := mul_comm a b
    have hfab := congr_arg f hcomm
    rw [map_mul, map_mul, ha, hb] at hfab
    have h00 := congr_fun (congr_fun hfab 0) 0
    simp [E01, E10] at h00
  · exact ⟨OMA.P378422.p₀, OMA.P378422.p₀_mem⟩
  · have hP : {p : OMA.P378422.A | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ¬ (∀ a : OMA.P378422.A, p * a = a ∧ a * p = a)} = {OMA.P378422.p₀} := by
      ext p
      constructor
      · intro hp
        exact OMA.P378422.eq_p₀_of_mem hp
      · rintro rfl
        exact OMA.P378422.p₀_mem
    rw [hP]
    exact isCompact_singleton
  · have hP : {p : OMA.P378422.A | IsSelfAdjoint p ∧ p * p = p ∧ p ≠ 0 ∧
        ¬ (∀ a : OMA.P378422.A, p * a = a ∧ a * p = a)} = {OMA.P378422.p₀} := by
      ext p
      constructor
      · intro hp
        exact OMA.P378422.eq_p₀_of_mem hp
      · rintro rfl
        exact OMA.P378422.p₀_mem
    rw [hP]
    exact isConnected_singleton
