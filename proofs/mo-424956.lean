import OMAStatements.S_mo_424956
import Mathlib
open OMA.S_mo_424956 Filter Topology
noncomputable section
private abbrev T := Real.smoothTransition
private lemma sm (k : ℕ) : ContDiff ℝ k T := by exact Real.smoothTransition.contDiff
private lemma ds (k : ℕ) : ContDiff ℝ k (deriv T) := by exact (sm (k+1)).deriv'
private lemma compactD : HasCompactSupport (deriv T) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Set.Icc (0:ℝ) 1)
  intro x hx
  change deriv T x ≠ 0 at hx
  by_contra hn
  simp only [Set.mem_Icc, not_and_or, not_le] at hn
  rcases hn with h | h
  · have e : T =ᶠ[𝓝 x] (fun _ => 0) := (gt_mem_nhds h).mono fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    exact hx (by rw [e.deriv_eq]; simp)
  · have e : T =ᶠ[𝓝 x] (fun _ => 1) := (lt_mem_nhds h).mono fun y hy => Real.smoothTransition.one_of_one_le hy.le
    exact hx (by rw [e.deriv_eq]; simp)
private lemma compactI (j : ℕ) : HasCompactSupport (iteratedDeriv j (deriv T)) := by
  induction j with
  | zero => simpa using compactD
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
private lemma pack (m : ℕ) : ∃ F : ℕ → ℝ → ℝ, (∀ n, InClass m (F n)) ∧ ∀ i j : ℕ, i < j → ∃ x, F i x = 1 ∧ F j x = 0 := by
  choose B hB using fun j => (compactI j).exists_bound_of_continuous ((ds j).continuous_iteratedDeriv j le_rfl)
  let S := ∑ j ∈ Finset.range (m+1), B j
  have hpos (j) : 0 ≤ B j := (norm_nonneg _).trans (hB j 0)
  have hs : 0 ≤ S := Finset.sum_nonneg fun j _ => hpos j
  let c := (1+S)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; rw [inv_le_one₀ (by linarith)]; linarith
  refine ⟨fun n x => T (c*x - n), ?_, ?_⟩
  · intro n
    let g := fun y : ℝ => deriv T (y - n)
    have hg (k : ℕ) : ContDiff ℝ k g := (ds k).comp (contDiff_id.sub contDiff_const)
    refine ⟨fun x y h => Real.smoothTransition.monotone (sub_le_sub_right (mul_le_mul_of_nonneg_left h hc.le) _), ?_, ?_, fun x => c * g (c*x), ?_, contDiff_const.mul ((hg m).comp (contDiff_const.mul contDiff_id)), fun j => c*B j, ?_, ?_⟩
    · apply Filter.Tendsto.congr' (l₁ := atBot) (l₂ := 𝓝 0)
        ((eventually_le_atBot ((n:ℝ)/c)).mono fun x hx => by
          symm
          exact Real.smoothTransition.zero_of_nonpos (by have := (le_div_iff₀ hc).mp hx; linarith))
      exact tendsto_const_nhds
    · apply Filter.Tendsto.congr' (l₁ := atTop) (l₂ := 𝓝 1)
        ((eventually_ge_atTop (((n:ℝ)+1)/c)).mono fun x hx => by
          symm
          exact Real.smoothTransition.one_of_one_le (by have := (div_le_iff₀ hc).mp hx; linarith))
      exact tendsto_const_nhds
    · intro x
      have hh := ((sm 1).differentiable (by norm_num)).differentiableAt (x := c*x-n)
      simpa [g, Function.comp_def, mul_comm] using hh.hasDerivAt.comp x (((hasDerivAt_id x).const_mul c).sub_const (n:ℝ))
    · intro j _ x
      have hh : ContDiff ℝ j (fun z : ℝ => g (c*z)) := (hg j).comp (contDiff_const.mul contDiff_id)
      rw [iteratedDeriv_const_mul c (hh.contDiffAt (x := x)), iteratedDeriv_comp_const_mul (hg j), abs_mul, abs_of_pos hc]
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [abs_mul, abs_of_nonneg (pow_nonneg hc.le j)]
      apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hc.le hc1))
      simpa [g, iteratedDeriv_comp_sub_const, Real.norm_eq_abs] using hB j (c*x-n)
    · rw [← Finset.mul_sum]; change (1+S)⁻¹ * S ≤ 1; rw [inv_mul_eq_div, div_le_one (by linarith)]; linarith
  · intro i j hij
    refine ⟨(j:ℝ)/c, ?_, ?_⟩
    · apply Real.smoothTransition.one_of_one_le
      rw [mul_div_cancel₀ _ hc.ne']; have H : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
      linarith
    · apply Real.smoothTransition.zero_of_nonpos
      rw [mul_div_cancel₀ _ hc.ne']; linarith
private lemma collide {N : ℕ} (a : ℕ → Fin N) : ∃ i j, i < j ∧ a i = a j := by
  by_contra! h
  have hi : Function.Injective a := fun {i j} he => by
    rcases lt_trichotomy i j with hh|hh|hh
    · exact (h i j hh he).elim
    · exact hh
    · exact (h j i hh he.symm).elim
  haveI := Finite.of_injective a hi
  exact not_finite ℕ
theorem OMA.solution : type_of% @OMA.S_mo_424956.main := by
  intro m ε _ he N
  obtain ⟨F,hF,sep⟩ := pack m
  constructor
  · rintro ⟨g,h⟩
    choose a ha using fun n => h _ (hF n)
    obtain ⟨i,j,hij,eq⟩ := collide a
    obtain ⟨x,h1,h0⟩ := sep i j hij
    have p := (abs_le.mp (ha i x)).2
    have q := (abs_le.mp (ha j x)).1
    rw [h1,eq] at p; rw [h0] at q; linarith
  · rintro ⟨l,u,w,h⟩
    choose a ha using fun n => h _ (hF n)
    obtain ⟨i,j,hij,eq⟩ := collide a
    obtain ⟨x,h1,h0⟩ := sep i j hij
    have p := (ha i x).2
    have q := (ha j x).1
    rw [h1,eq] at p; rw [h0] at q; linarith [w (a j) x]
