import OMAStatements.S_mo_261999

namespace OMA.X_mo_261999

open Filter Topology InnerProductSpace OMA.S_mo_261999

variable {𝕜 H J : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private noncomputable def proj (b : HilbertBasis J 𝕜 H) (s : Finset J) : H →L[𝕜] H :=
  ∑ i ∈ s, rankOne 𝕜 (b i) (b i)

private lemma proj_apply (b : HilbertBasis J 𝕜 H) (s : Finset J) (x : H) :
    proj b s x = ∑ i ∈ s, inner 𝕜 (b i) x • b i := by
  simp [proj]

private lemma proj_selfadj (b : HilbertBasis J 𝕜 H) (s : Finset J) (x y : H) :
    inner 𝕜 (proj b s x) y = inner 𝕜 x (proj b s y) := by
  simp [proj_apply,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    inner_conj_symm,mul_comm]

private lemma proj_idem (b : HilbertBasis J 𝕜 H) (s : Finset J) (x : H) :
    proj b s (proj b s x) = proj b s x := by
  classical
  simp only [proj_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [b.orthonormal.inner_right_sum _ hi]

private lemma proj_norm (b : HilbertBasis J 𝕜 H) (s : Finset J) (x : H) :
    ‖proj b s x‖ ≤ ‖x‖ := by
  have h : ‖proj b s x‖ ^ 2 ≤ ‖proj b s x‖ * ‖x‖ := by
    calc
      _ = ‖inner 𝕜 (proj b s x) (proj b s x)‖ := by rw [← inner_self_re_eq_norm,inner_self_eq_norm_sq]
      _ = ‖inner 𝕜 (proj b s x) x‖ := by rw [← proj_selfadj,proj_idem]
      _ ≤ _ := norm_inner_le_norm _ _
  by_contra! hc
  nlinarith [mul_pos (lt_of_le_of_lt (norm_nonneg x) hc) (sub_pos.mpr hc)]

private lemma proj_lim (b : HilbertBasis J 𝕜 H) (s : ℕ → Finset J)
    (hs : Tendsto s atTop atTop) (x : H) :
    Tendsto (fun n => proj b (s n) x) atTop (𝓝 x) := by
  simpa [proj_apply,b.repr_apply_apply,Function.comp_def] using (b.hasSum_repr x).comp hs

private lemma square_apply (b : HilbertBasis J 𝕜 H) (s : Finset J) (T : H →L[𝕜] H) (z : H) :
    squareSum 𝕜 b T s z = proj b s (T (proj b s z)) := by
  simp [squareSum,proj_apply,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private lemma compress_cost {I : Type} [Countable I] (u v : I → H)
    (T : H →L[𝕜] H) (ht : ∀ z, HasSum (fun i => inner 𝕜 (v i) z • u i) (T z))
    (b : HilbertBasis J 𝕜 H) (s : Finset J)
    {c₁ c₂ : ℝ} (h₁ : HasSum (fun i => ‖u i - proj b s (u i)‖ * ‖v i‖) c₁)
    (h₂ : HasSum (fun i => ‖proj b s (u i)‖ * ‖v i - proj b s (v i)‖) c₂) :
    c₁+c₂ ∈ costs 𝕜 (T - squareSum 𝕜 b T s) := by
  let P := proj b s
  let u' : I ⊕ I → H := Sum.elim (fun i => u i - P (u i)) (fun i => P (u i))
  let v' : I ⊕ I → H := Sum.elim v (fun i => v i - P (v i))
  refine ⟨I ⊕ I,inferInstance,u',v',HasSum.sum h₁ h₂,?_⟩
  intro z
  have hleft : HasSum (fun i => inner 𝕜 (v i) z • (u i - P (u i))) (T z - P (T z)) := by
    simpa [smul_sub] using (ht z).sub (P.hasSum (ht z))
  have hright : HasSum (fun i => inner 𝕜 (v i - P (v i)) z • P (u i))
      (P (T z) - P (T (P z))) := by
    simpa [inner_sub_left,proj_selfadj,sub_smul,P] using (P.hasSum (ht z)).sub (P.hasSum (ht (P z)))
  have h : HasSum (fun i => inner 𝕜 (v' i) z • u' i)
      ((T z - P (T z)) + (P (T z) - P (T (P z)))) := HasSum.sum hleft hright
  simpa [square_apply,P] using h

private lemma cost_nonneg (T : H →L[𝕜] H) (c : ℝ) (hc : c ∈ costs 𝕜 T) : 0 ≤ c := by
  obtain ⟨I,_,u,v,hu,_⟩ := hc
  rw [← hu.tsum_eq]
  exact tsum_nonneg fun _ => by positivity

end OMA.X_mo_261999

open Filter Topology OMA.S_mo_261999 OMA.X_mo_261999 in
theorem OMA.solution : type_of% @OMA.S_mo_261999.main := by
  intro 𝕜 H J _ _ _ _ _ b s hs T hT
  classical
  obtain ⟨c,I,hI,u,v,hu,ht⟩ := hT
  let : Countable I := hI
  let P (n : ℕ) := proj b (s n)
  let f (n : ℕ) (i : I) := ‖u i - P n (u i)‖ * ‖v i‖
  let g (n : ℕ) (i : I) := ‖P n (u i)‖ * ‖v i - P n (v i)‖
  let bound (i : I) := 2 * (‖u i‖ * ‖v i‖)
  have hsum : Summable bound := hu.summable.mul_left 2
  have hdiff (n : ℕ) (x : H) : ‖x - P n x‖ ≤ 2 * ‖x‖ := by
    have h := norm_sub_le x (P n x)
    linarith [proj_norm b (s n) x]
  have hf (n : ℕ) (i : I) : ‖f n i‖ ≤ bound i := by
    dsimp [f,bound]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hdiff n (u i)) (norm_nonneg (v i))]
  have hg (n : ℕ) (i : I) : ‖g n i‖ ≤ bound i := by
    dsimp [g,bound]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_le_mul (proj_norm b (s n) (u i)) (hdiff n (v i))
      (norm_nonneg _) (norm_nonneg _)]
  have Hf (n : ℕ) : Summable (f n) := hsum.of_norm_bounded (hf n)
  have Hg (n : ℕ) : Summable (g n) := hsum.of_norm_bounded (hg n)
  have limd (x : H) : Tendsto (fun n => ‖x - P n x‖) atTop (𝓝 0) := by
    simpa [P] using ((tendsto_const_nhds (x := x) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)).sub (proj_lim b s hs x)).norm
  have limf : Tendsto (fun n => ∑' i, f n i) atTop (𝓝 0) := by
    have h (i : I) : Tendsto (fun n => f n i) atTop (𝓝 0) := by
      simpa [f] using (limd (u i)).mul_const ‖v i‖
    simpa using tendsto_tsum_of_dominated_convergence hsum h (Eventually.of_forall hf)
  have limg : Tendsto (fun n => ∑' i, g n i) atTop (𝓝 0) := by
    have h (i : I) : Tendsto (fun n => g n i) atTop (𝓝 0) := by
      simpa [g,P] using (proj_lim b s hs (u i)).norm.mul (limd (v i))
    simpa using tendsto_tsum_of_dominated_convergence hsum h (Eventually.of_forall hg)
  have mem (n : ℕ) : (∑' i, f n i) + (∑' i, g n i) ∈ costs 𝕜 (T - squareSum 𝕜 b T (s n)) :=
    compress_cost u v T ht b (s n) (Hf n).hasSum (Hg n).hasSum
  apply squeeze_zero _ _ (by simpa using limf.add limg)
  · intro n
    exact le_csInf ⟨_,mem n⟩ fun c hc => cost_nonneg _ c hc
  · intro n
    exact csInf_le ⟨0,fun c hc => cost_nonneg _ c hc⟩ (mem n)

