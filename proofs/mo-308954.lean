import OMAStatements.S_mo_308954

open scoped BigOperators
open Filter
open OMA.S_mo_308954

namespace OMA.X_mo_308954

abbrev Seq := lp (fun _ : ℕ => ℝ) 1
abbrev Ambient := Seq × ℝ

noncomputable def vectors (n : ℕ) : Ambient :=
  (lp.single 1 n (1 : ℝ), 0)

noncomputable def evaluate (n : ℕ) : Ambient →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 n).comp (ContinuousLinearMap.fst ℝ Seq ℝ)

noncomputable def functionals (n : ℕ) : Ambient →L[ℝ] ℝ :=
  evaluate n + ((n : ℝ) + 1) • ContinuousLinearMap.snd ℝ Seq ℝ

theorem evaluate_apply (n : ℕ) (x : Ambient) : evaluate n x = x.1 n := rfl

theorem functionals_apply (n : ℕ) (x : Ambient) :
    functionals n x = x.1 n + ((n : ℝ) + 1) * x.2 := rfl

theorem biorthogonal (i j : ℕ) :
    functionals i (vectors j) = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [functionals_apply, vectors, lp.single_apply, h]

theorem closedSpan_snd (x : closedSpan (𝕜 := ℝ) vectors) : (x : Ambient).2 = 0 := by
  let p := ContinuousLinearMap.snd ℝ Seq ℝ
  have hspan : Submodule.span ℝ (Set.range vectors) ≤ LinearMap.ker p.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rfl
  exact Submodule.topologicalClosure_minimal _ hspan p.isClosed_ker x.property

noncomputable def basisVector (n : ℕ) : closedSpan (𝕜 := ℝ) vectors :=
  ⟨vectors n, Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self n))⟩

theorem isBasic : IsBasicSequence (𝕜 := ℝ) vectors := by
  let E := closedSpan (𝕜 := ℝ) vectors
  refine ⟨{ basis := basisVector
            coord := fun n => (evaluate n).comp E.subtypeL
            ortho := ?_
            expansion := ?_ }, fun _ => rfl⟩
  · intro i j
    change (lp.single 1 j 1 : Seq) i =
      @Pi.single ℕ (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) j 1 i
    have hDec : (fun a b : ℕ => Classical.propDecidable (a = b)) = instDecidableEqNat :=
      Subsingleton.elim _ _
    rw [hDec]
    exact lp.single_apply (E := fun _ : ℕ => ℝ) 1 j 1 i
  · intro x
    apply (E.isEmbedding_subtypeL.isInducing.hasSum_iff _ _).mp
    change HasSum (fun i => ((x : Ambient).1 i) • vectors i) (x : Ambient)
      (SummationFilter.conditional ℕ)
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    have h := (lp.hasSum_single (p := 1) (by norm_num) (x : Ambient).1).tendsto_sum_nat
    let incl := ContinuousLinearMap.inl ℝ Seq ℝ
    have h' := (incl.continuous.tendsto (x : Ambient).1).comp h
    have hx : incl (x : Ambient).1 = (x : Ambient) := Prod.ext rfl (closedSpan_snd x).symm
    rw [hx] at h'
    have hterm (i : ℕ) : incl (lp.single 1 i ((x : Ambient).1 i)) =
        ((x : Ambient).1 i) • vectors i := by
      have hsingle : lp.single 1 i ((x : Ambient).1 i) =
          ((x : Ambient).1 i) • (lp.single 1 i (1 : ℝ) : Seq) := by
        rw [← lp.single_smul, smul_eq_mul, mul_one]
      rw [hsingle, map_smul]
      rfl
    change Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, ((x : Ambient).1 i) • vectors i)
      atTop (nhds (x : Ambient))
    change Tendsto (fun n : ℕ => incl (∑ i ∈ Finset.range n, lp.single 1 i ((x : Ambient).1 i)))
      atTop (nhds (x : Ambient)) at h'
    simpa only [map_sum, hterm] using h' 

theorem projection_lower_bound (n : ℕ) : (n : ℝ) + 1 ≤
    ‖initialProjection vectors functionals (n + 1)‖ := by
  let x : Ambient := (0, 1)
  let S := initialProjection vectors functionals (n + 1)
  have h_eval : evaluate n (S x) = (n : ℝ) + 1 := by
    change evaluate n ((∑ i ∈ Finset.range (n + 1),
      (functionals i).smulRight (vectors i)) x) = _
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, map_sum,
      map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
    · simp [evaluate_apply, functionals_apply, x, vectors]
    · intro i _ h
      simp [evaluate_apply, vectors, Pi.single_eq_of_ne (Ne.symm h)]
  have hx : ‖x‖ = 1 := by simp [x, Prod.norm_def]
  calc
    (n : ℝ) + 1 = ‖evaluate n (S x)‖ := by rw [h_eval, Real.norm_eq_abs, abs_of_nonneg]; positivity
    _ ≤ ‖(S x).1‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖S x‖ := norm_fst_le _
    _ ≤ ‖S‖ := by simpa [hx] using S.le_opNorm x

end OMA.X_mo_308954

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308954.main) := by
  intro h
  open OMA.X_mo_308954 in
  obtain ⟨C, hC⟩ := (h ℝ Ambient vectors functionals biorthogonal).mp isBasic
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hn' := (OMA.X_mo_308954.projection_lower_bound n).trans (hC (n + 1))
  linarith
