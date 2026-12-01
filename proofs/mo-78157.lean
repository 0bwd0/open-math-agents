import OMAStatements.S_mo_78157

namespace OMA.Proof_mo_78157

open OMA.S_mo_78157
open scoped InnerProductSpace

private noncomputable def reflOp (u : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ ({u} : Set E)).orthogonal.reflection

private lemma reflOp_apply (u x : E) (_hu : u ≠ 0) :
    reflOp u x = x - (2 * ⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u := by
  dsimp [reflOp]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply]
  have hp : (Submodule.span ℝ ({u} : Set E)).starProjection x = (⟪u, x⟫_ℝ / ‖u‖ ^ 2) • u := by
    rw [Submodule.starProjection_singleton]
    simp
  rw [hp]
  module

private lemma reflOp_self (u x : E) : reflOp u (reflOp u x) = x := by
  dsimp [reflOp]
  exact Submodule.reflection_reflection _ x

private noncomputable def wordEval (n : Fin 3 → E) : List (Fin 3) → (E ≃ₗᵢ[ℝ] E)
  | [] => LinearIsometryEquiv.refl ℝ E
  | i :: L => (reflOp (n i)).trans (wordEval n L)

private lemma wordEval_nil (n : Fin 3 → E) (x : E) : wordEval n [] x = x := rfl

private lemma wordEval_cons (n : Fin 3 → E) (i : Fin 3) (L : List (Fin 3)) (x : E) :
    wordEval n (i :: L) x = wordEval n L (reflOp (n i) x) := rfl

private lemma wordEval_append (n : Fin 3 → E) (L₁ L₂ : List (Fin 3)) (x : E) :
    wordEval n (L₁ ++ L₂) x = wordEval n L₂ (wordEval n L₁ x) := by
  induction L₁ generalizing x with
  | nil => rfl
  | cons i L₁ ih => exact ih (reflOp (n i) x)

private lemma wordEval_inv (n : Fin 3 → E) (L : List (Fin 3)) (x : E) :
    wordEval n L.reverse (wordEval n L x) = x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    rw [List.reverse_cons, wordEval_append, wordEval_cons, wordEval_cons, wordEval_nil,
      ih, reflOp_self]

private noncomputable def cyc : ℕ → Fin 3 := fun k => ⟨k % 3, Nat.mod_lt _ (by decide)⟩

private lemma region_mono (n : Fin 3 → E) (s : ℕ → Fin 3) {a b : ℕ} (h : a ≤ b) :
    region n s a ⊆ region n s b := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih => exact ih.trans Set.subset_union_left

private lemma region_step_refl (n : Fin 3 → E) (s : ℕ → Fin 3) (k : ℕ) :
    (fun x => reflOp (n (s k)) x) '' region n s k ⊆ region n s (k + 1) := by
  intro y hy
  right
  exact hy

private lemma wordEval_mem_region (n : Fin 3 → E) (L : List (Fin 3)) :
    ∀ x ∈ region n cyc 0, wordEval n L x ∈ region n cyc (3 * L.length) := by
  induction L using List.reverseRecOn with
  | nil =>
    intro x hx
    simpa [wordEval] using hx
  | append_singleton L i ih =>
    intro x hx
    have hL : wordEval n L x ∈ region n cyc (3 * L.length) := ih x hx
    have hle1 : 3 * L.length ≤ 3 * L.length + i.val := by omega
    have hmem1 : wordEval n L x ∈ region n cyc (3 * L.length + i.val) :=
      region_mono n cyc hle1 hL
    have hcyc : cyc (3 * L.length + i.val) = i := by
      ext
      dsimp [cyc]
      have hi : i.val < 3 := i.isLt
      omega
    have hrefl : reflOp (n i) (wordEval n L x) ∈ region n cyc (3 * L.length + i.val + 1) := by
      have hrefl' := region_step_refl n cyc (3 * L.length + i.val) ⟨wordEval n L x, hmem1, rfl⟩
      rwa [hcyc] at hrefl'
    have hle2 : 3 * L.length + i.val + 1 ≤ 3 * (L ++ [i]).length := by
      have hi : i.val < 3 := i.isLt
      simp only [List.length_append, List.length_singleton]
      omega
    rw [wordEval_append, wordEval_cons, wordEval_nil]
    exact region_mono n cyc hle2 hrefl

private lemma exists_pos_dual (n : Fin 3 → E) (hn : LinearIndependent ℝ n) :
    ∃ c : E, ∀ i : Fin 3, ⟪n i, c⟫_ℝ = 1 := by
  let T : E →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun v i => ⟪n i, v⟫_ℝ
      map_add' := fun u v => by ext i; exact inner_add_right _ _ _
      map_smul' := fun r v => by ext i; exact inner_smul_right _ _ _ }
  have hspan : Submodule.span ℝ (Set.range n) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hn, Fintype.card_fin]
    exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hperp : ∀ w ∈ Submodule.span ℝ (Set.range n), ⟪w, v⟫_ℝ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨i, rfl⟩
        exact congrFun hv i
      · exact inner_zero_left _
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro r x _ hx; rw [inner_smul_left, hx, mul_zero]
    have hvv : ⟪v, v⟫_ℝ = 0 := hperp v (by rw [hspan]; trivial)
    exact inner_self_eq_zero.mp hvv
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3), Module.finrank_pi_fintype]
    simp
  have hrange : LinearMap.range T = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [LinearMap.finrank_range_of_inj hinj, hfin])
  obtain ⟨c, hc⟩ :=
    LinearMap.mem_range.mp (hrange.symm ▸ Submodule.mem_top : (fun _ : Fin 3 => (1 : ℝ)) ∈ LinearMap.range T)
  exact ⟨c, fun i => congrFun hc i⟩

private lemma sector_2d {n : Fin 3 → E} (hn : LinearIndependent ℝ n)
    (i₀ i₁ : Fin 3) (hne : i₀ ≠ i₁) :
    ∃ M : ℕ, ∀ z : E, ∃ L : List (Fin 3),
      L.length ≤ M ∧ (∀ i ∈ L, i = i₀ ∨ i = i₁) ∧
      0 ≤ ⟪n i₀, wordEval n L z⟫_ℝ ∧ 0 ≤ ⟪n i₁, wordEval n L z⟫_ℝ := by
  let a : E := n i₀
  let b : E := n i₁
  have ha0 : a ≠ 0 := hn.ne_zero i₀
  have hb0 : b ≠ 0 := hn.ne_zero i₁
  let u₁ : E := ‖a‖⁻¹ • a
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha0)]
  let w₂ : E := b - ⟪u₁, b⟫_ℝ • u₁
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have hb_eq : b = (⟪u₁, b⟫_ℝ * ‖a‖⁻¹) • a := by
      have h1 : b = ⟪u₁, b⟫_ℝ • u₁ := sub_eq_zero.mp h0
      dsimp [u₁] at h1
      rw [smul_smul] at h1
      exact h1
    have hlin : (1 : ℝ) • b + (-(⟪u₁, b⟫_ℝ * ‖a‖⁻¹)) • a = 0 := by
      rw [one_smul]
      nth_rw 1 [hb_eq]
      module
    have hzero : ∀ c₁ c₂ : ℝ, c₁ • b + c₂ • a = 0 → c₁ = 0 := by
      intro c₁ c₂ hsum
      let g : Fin 3 → ℝ := fun i => if i = i₁ then c₁ else if i = i₀ then c₂ else 0
      have hg : ∑ i : Fin 3, g i • n i = 0 := by
        rw [← Finset.add_sum_erase Finset.univ (fun i => g i • n i) (Finset.mem_univ i₁)]
        rw [← Finset.add_sum_erase (Finset.univ.erase i₁) (fun i => g i • n i)
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₀⟩)]
        have hrem : ∑ i ∈ (Finset.univ.erase i₁).erase i₀, g i • n i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_erase, Finset.mem_erase] at hi
          simp [g, hi.1, hi.2.1]
        rw [hrem, add_zero]
        have hg1 : g i₁ = c₁ := if_pos rfl
        have hg0 : g i₀ = c₂ := by simp [g, hne]
        rw [hg1, hg0]
        exact hsum
      have hgi := Fintype.linearIndependent_iff.mp hn g hg i₁
      simpa [g] using hgi
    exact one_ne_zero (hzero 1 (-(⟪u₁, b⟫_ℝ * ‖a‖⁻¹)) hlin)
  let u₂ : E := ‖w₂‖⁻¹ • w₂
  have hu₂ : ‖u₂‖ = 1 := by
    dsimp [u₂]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₂_ne)]
  have hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0 := by
    dsimp [u₂, w₂]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu₁]
    ring
  have hu₂₁ : ⟪u₂, u₁⟫_ℝ = 0 := by rw [real_inner_comm, hu₁₂]
  let bhat : E := ‖b‖⁻¹ • b
  have hbhat : ‖bhat‖ = 1 := by
    dsimp [bhat]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0)]
  let b₁ : ℝ := ⟪u₁, bhat⟫_ℝ
  let b₂ : ℝ := ⟪u₂, bhat⟫_ℝ
  have hb_w : b = ⟪u₁, b⟫_ℝ • u₁ + ‖w₂‖ • u₂ := by
    have hu2w : ‖w₂‖ • u₂ = w₂ := by
      dsimp [u₂]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₂_ne), one_smul]
    rw [hu2w]
    dsimp [w₂]
    abel
  have hb₁_eq : b₁ = ‖b‖⁻¹ * ⟪u₁, b⟫_ℝ := by
    dsimp [b₁, bhat]; exact inner_smul_right _ _ _
  have hb₂_eq : b₂ = ‖b‖⁻¹ * ‖w₂‖ := by
    dsimp [b₂, bhat]
    rw [inner_smul_right]
    congr 1
    nth_rw 1 [hb_w]
    have h1 : ⟪u₂, ⟪u₁, b⟫_ℝ • u₁⟫_ℝ = 0 := by rw [inner_smul_right, hu₂₁, mul_zero]
    have h2 : ⟪u₂, ‖w₂‖ • u₂⟫_ℝ = ‖w₂‖ := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hu₂]; ring
    rw [inner_add_right, h1, h2, zero_add]
  have hb₂_pos : 0 < b₂ := by
    rw [hb₂_eq]
    have hpos1 : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
    have hpos2 : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    positivity
  have hbhat_eq : bhat = b₁ • u₁ + b₂ • u₂ := by
    dsimp [bhat]
    nth_rw 2 [hb_w]
    rw [smul_add, hb₁_eq, hb₂_eq]
    congr 1
    · exact smul_smul ‖b‖⁻¹ ⟪u₁, b⟫_ℝ u₁
    · exact smul_smul ‖b‖⁻¹ ‖w₂‖ u₂
  have hb_sq : b₁ ^ 2 + b₂ ^ 2 = 1 := by
    have hnorm := congrArg (fun x : E => ‖x‖ ^ 2) hbhat_eq
    rw [hbhat, one_pow] at hnorm
    have h12 : ⟪b₁ • u₁, b₂ • u₂⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_smul_right, hu₁₂]; ring
    have hn1 : ‖b₁ • u₁‖ ^ 2 = b₁ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₁, one_pow, mul_one]
    have hn2 : ‖b₂ • u₂‖ ^ 2 = b₂ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₂, one_pow, mul_one]
    rw [norm_add_sq_real, h12, hn1, hn2] at hnorm
    linarith
  have hb₁_lt : b₁ < 1 := by nlinarith [sq_pos_of_pos hb₂_pos]
  have hb₁_gt : -1 < b₁ := by nlinarith [sq_pos_of_pos hb₂_pos]
  let θ₀ : ℝ := Real.arccos b₁
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hb₁_lt
  have hθ₀_lt : θ₀ < Real.pi := Real.arccos_lt_pi.mpr hb₁_gt
  have hcos_θ₀ : Real.cos θ₀ = b₁ := Real.cos_arccos hb₁_gt.le hb₁_lt.le
  have hsin_θ₀ : Real.sin θ₀ = b₂ := by
    dsimp [θ₀]
    rw [Real.sin_arccos]
    have : 1 - b₁ ^ 2 = b₂ ^ 2 := by linarith
    rw [this, Real.sqrt_sq hb₂_pos.le]
  let δ : ℝ := Real.pi - θ₀
  have hδ_pos : 0 < δ := sub_pos.mpr hθ₀_lt
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.pi / δ)
  refine ⟨2 * M₀ + 1, fun z => ?_⟩
  let x₁ : ℝ := ⟪u₁, z⟫_ℝ
  let x₂ : ℝ := ⟪u₂, z⟫_ℝ
  let zc : ℂ := (x₁ : ℂ) + (x₂ : ℂ) * Complex.I
  let r : ℝ := ‖zc‖
  let φ : ℝ := zc.arg
  have hzc_eq : (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) = zc :=
    Complex.norm_mul_exp_arg_mul_I zc
  have hx₁_eq : x₁ = r * Real.cos φ := by
    have hre := congrArg Complex.re hzc_eq
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      zero_mul, sub_zero] at hre
    have hzc_re : zc.re = x₁ := by simp [zc]
    linarith
  have hx₂_eq : x₂ = r * Real.sin φ := by
    have him := congrArg Complex.im hzc_eq
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero] at him
    have hzc_im : zc.im = x₂ := by simp [zc]
    linarith
  have hstep_a : ∀ y : E, ∀ t : ℝ,
      ⟪u₁, y⟫_ℝ = r * Real.cos t → ⟪u₂, y⟫_ℝ = r * Real.sin t →
      ⟪u₁, reflOp a y⟫_ℝ = r * Real.cos (Real.pi - t) ∧
        ⟪u₂, reflOp a y⟫_ℝ = r * Real.sin (Real.pi - t) := by
    intro y t hy1 hy2
    rw [reflOp_apply a y ha0]
    have ha_eq : a = ‖a‖ • u₁ := by
      dsimp [u₁]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0), one_smul]
    have ha_norm : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have ha_in : ⟪a, y⟫_ℝ = ‖a‖ * ⟪u₁, y⟫_ℝ := by
      nth_rw 1 [ha_eq]; rw [inner_smul_left]; simp
    have hu1_a : ⟪u₁, a⟫_ℝ = ‖a‖ := by
      nth_rw 1 [ha_eq]; rw [inner_smul_right, real_inner_self_eq_norm_sq, hu₁]; ring
    have hu2_a : ⟪u₂, a⟫_ℝ = 0 := by
      nth_rw 1 [ha_eq]; rw [inner_smul_right, hu₂₁, mul_zero]
    have hin1 : ⟪u₁, y - (2 * ⟪a, y⟫_ℝ / ‖a‖ ^ 2) • a⟫_ℝ = -⟪u₁, y⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, ha_in, hu1_a]
      field_simp [ha_norm.ne']
      ring
    have hin2 : ⟪u₂, y - (2 * ⟪a, y⟫_ℝ / ‖a‖ ^ 2) • a⟫_ℝ = ⟪u₂, y⟫_ℝ := by
      rw [inner_sub_right, inner_smul_right, hu2_a]
      ring
    rw [hin1, hin2, hy1, hy2, Real.cos_pi_sub, Real.sin_pi_sub]
    exact ⟨by ring, rfl⟩
  have hstep_b : ∀ y : E, ∀ t : ℝ,
      ⟪u₁, y⟫_ℝ = r * Real.cos t → ⟪u₂, y⟫_ℝ = r * Real.sin t →
      ⟪u₁, reflOp b y⟫_ℝ = r * Real.cos (2 * θ₀ + Real.pi - t) ∧
        ⟪u₂, reflOp b y⟫_ℝ = r * Real.sin (2 * θ₀ + Real.pi - t) := by
    intro y t hy1 hy2
    rw [reflOp_apply b y hb0]
    have hb_eq : b = ‖b‖ • bhat := by
      dsimp [bhat]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb0), one_smul]
    have hb_norm : 0 < ‖b‖ := norm_pos_iff.mpr hb0
    have hin_b : ⟪bhat, y⟫_ℝ = b₁ * ⟪u₁, y⟫_ℝ + b₂ * ⟪u₂, y⟫_ℝ := by
      nth_rw 1 [hbhat_eq]
      rw [inner_add_left]
      have hb1y : ⟪b₁ • u₁, y⟫_ℝ = b₁ * ⟪u₁, y⟫_ℝ := by rw [inner_smul_left]; simp
      have hb2y : ⟪b₂ • u₂, y⟫_ℝ = b₂ * ⟪u₂, y⟫_ℝ := by rw [inner_smul_left]; simp
      rw [hb1y, hb2y]
    have hb_in : ⟪b, y⟫_ℝ = ‖b‖ * ⟪bhat, y⟫_ℝ := by
      nth_rw 1 [hb_eq]; rw [inner_smul_left]; simp
    have hu1_b : ⟪u₁, b⟫_ℝ = ‖b‖ * b₁ := by
      nth_rw 1 [hb_eq]; rw [inner_smul_right]
    have hu2_b : ⟪u₂, b⟫_ℝ = ‖b‖ * b₂ := by
      nth_rw 1 [hb_eq]; rw [inner_smul_right]
    have hsub1 : ⟪u₁, y - (2 * ⟪b, y⟫_ℝ / ‖b‖ ^ 2) • b⟫_ℝ =
        ⟪u₁, y⟫_ℝ - 2 * ⟪bhat, y⟫_ℝ * b₁ := by
      rw [inner_sub_right, inner_smul_right, hb_in, hu1_b]
      field_simp [hb_norm.ne']
    have hsub2 : ⟪u₂, y - (2 * ⟪b, y⟫_ℝ / ‖b‖ ^ 2) • b⟫_ℝ =
        ⟪u₂, y⟫_ℝ - 2 * ⟪bhat, y⟫_ℝ * b₂ := by
      rw [inner_sub_right, inner_smul_right, hb_in, hu2_b]
      field_simp [hb_norm.ne']
    rw [hsub1, hsub2, hin_b, hy1, hy2, ← hcos_θ₀, ← hsin_θ₀]
    have hc : r * Real.cos t - 2 * (Real.cos θ₀ * (r * Real.cos t) +
        Real.sin θ₀ * (r * Real.sin t)) * Real.cos θ₀ =
        r * Real.cos (2 * θ₀ + Real.pi - t) := by
      rw [show 2 * θ₀ + Real.pi - t = Real.pi + (2 * θ₀ - t) by ring, Real.cos_add,
        Real.cos_pi, Real.sin_pi, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul]
      have hcs := Real.cos_sq_add_sin_sq θ₀
      ring
    have hs : r * Real.sin t - 2 * (Real.cos θ₀ * (r * Real.cos t) +
        Real.sin θ₀ * (r * Real.sin t)) * Real.sin θ₀ =
        r * Real.sin (2 * θ₀ + Real.pi - t) := by
      rw [show 2 * θ₀ + Real.pi - t = Real.pi + (2 * θ₀ - t) by ring, Real.sin_add,
        Real.cos_pi, Real.sin_pi, Real.sin_sub, Real.cos_two_mul, Real.sin_two_mul]
      have hcs := Real.cos_sq_add_sin_sq θ₀
      linear_combination -2 * r * Real.sin t * hcs
    exact ⟨hc, hs⟩
  have hstep_ba : ∀ y : E, ∀ t : ℝ,
      ⟪u₁, y⟫_ℝ = r * Real.cos t → ⟪u₂, y⟫_ℝ = r * Real.sin t →
      ⟪u₁, reflOp a (reflOp b y)⟫_ℝ = r * Real.cos (t + 2 * δ) ∧
        ⟪u₂, reflOp a (reflOp b y)⟫_ℝ = r * Real.sin (t + 2 * δ) := by
    intro y t hy1 hy2
    obtain ⟨hb1, hb2⟩ := hstep_b y t hy1 hy2
    obtain ⟨ha1, ha2⟩ := hstep_a (reflOp b y) (2 * θ₀ + Real.pi - t) hb1 hb2
    have h1 : Real.pi - (2 * θ₀ + Real.pi - t) = t + 2 * δ - 2 * Real.pi := by
      dsimp [δ]; ring
    rw [h1, Real.cos_sub_two_pi] at ha1
    rw [h1, Real.sin_sub_two_pi] at ha2
    exact ⟨ha1, ha2⟩
  let stepL : ℕ → List (Fin 3) := Nat.rec [] (fun _ acc => acc ++ [i₁, i₀])
  have hstepL_len : ∀ k : ℕ, (stepL k).length = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (stepL k ++ [i₁, i₀]).length = 2 * (k + 1)
      rw [List.length_append, List.length_cons, List.length_cons, List.length_nil, ih]
      ring
  have hstepL_mem : ∀ k : ℕ, ∀ i ∈ stepL k, i = i₀ ∨ i = i₁ := by
    intro k
    induction k with
    | zero => intro i hi; simp [stepL] at hi
    | succ k ih =>
      intro i hi
      change i ∈ stepL k ++ [i₁, i₀] at hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | rfl | rfl
      · exact ih i hi
      · right; rfl
      · left; rfl
  have hstepL_eval : ∀ k : ℕ,
      ⟪u₁, wordEval n (stepL k) z⟫_ℝ = r * Real.cos (φ + (k : ℝ) * (2 * δ)) ∧
        ⟪u₂, wordEval n (stepL k) z⟫_ℝ = r * Real.sin (φ + (k : ℝ) * (2 * δ)) := by
    intro k
    induction k with
    | zero =>
      change ⟪u₁, wordEval n [] z⟫_ℝ = _ ∧ ⟪u₂, wordEval n [] z⟫_ℝ = _
      simp only [wordEval_nil, CharP.cast_eq_zero, zero_mul, add_zero]
      exact ⟨hx₁_eq, hx₂_eq⟩
    | succ k ih =>
      have hsucc : stepL (k + 1) = stepL k ++ [i₁, i₀] := rfl
      rw [hsucc, wordEval_append]
      have hev : wordEval n [i₁, i₀] (wordEval n (stepL k) z) =
          reflOp a (reflOp b (wordEval n (stepL k) z)) := rfl
      rw [hev]
      obtain ⟨hk1, hk2⟩ := hstep_ba _ _ ih.1 ih.2
      rw [show φ + (k : ℝ) * (2 * δ) + 2 * δ = φ + ((k + 1 : ℕ) : ℝ) * (2 * δ) by
        push_cast; ring] at hk1 hk2
      exact ⟨hk1, hk2⟩
  let m : ℤ := Int.floor ((Real.pi / 2 - δ - φ) / (2 * Real.pi))
  let φ' : ℝ := φ + (m : ℝ) * (2 * Real.pi)
  have hφ'_upper : φ' ≤ Real.pi / 2 - δ := by
    have hm := Int.floor_le ((Real.pi / 2 - δ - φ) / (2 * Real.pi))
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_right hm hpi.le
    rw [div_mul_cancel₀ _ hpi.ne'] at hmul
    dsimp [φ']
    linarith
  have hφ'_lower : Real.pi / 2 - δ - 2 * Real.pi < φ' := by
    have hm := Int.lt_floor_add_one ((Real.pi / 2 - δ - φ) / (2 * Real.pi))
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmul := mul_lt_mul_of_pos_right hm hpi
    rw [div_mul_cancel₀ _ hpi.ne'] at hmul
    dsimp [φ']
    linarith
  have hex_k : ∃ k : ℕ, k ≤ M₀ ∧
      Real.pi / 2 - δ ≤ φ' + (k : ℝ) * (2 * δ) ∧
      φ' + (k : ℝ) * (2 * δ) ≤ Real.pi / 2 + δ := by
    have hpos_M : Real.pi / 2 - δ < φ' + (M₀ : ℝ) * (2 * δ) := by
      have h1 : Real.pi < (M₀ : ℝ) * δ := by
        have h := mul_lt_mul_of_pos_right hM₀ hδ_pos
        rwa [div_mul_cancel₀ _ hδ_pos.ne'] at h
      linarith
    let kset : ℕ → Prop := fun k => Real.pi / 2 - δ ≤ φ' + (k : ℝ) * (2 * δ)
    have hex : ∃ k : ℕ, kset k := ⟨M₀, hpos_M.le⟩
    classical
    let k := Nat.find hex
    have hk_le : k ≤ M₀ := Nat.find_min' hex hpos_M.le
    have hk_low : Real.pi / 2 - δ ≤ φ' + (k : ℝ) * (2 * δ) := Nat.find_spec hex
    have hk_high : φ' + (k : ℝ) * (2 * δ) ≤ Real.pi / 2 + δ := by
      cases hk_eq : k with
      | zero =>
        simp only [CharP.cast_eq_zero, zero_mul, add_zero]
        linarith
      | succ k' =>
        have hprev : ¬ kset k' := Nat.find_min hex (by omega)
        dsimp [kset] at hprev
        push Not at hprev
        push_cast
        linarith
    exact ⟨k, hk_le, hk_low, hk_high⟩
  rcases hex_k with ⟨k, hk_le, hlow, hhigh⟩
  let ψ := φ' + (k : ℝ) * (2 * δ)
  have hcos_eq : Real.cos (φ + (k : ℝ) * (2 * δ)) = Real.cos ψ := by
    have hdiff : ψ = φ + (k : ℝ) * (2 * δ) + (m : ℝ) * (2 * Real.pi) := by
      dsimp [ψ, φ']; ring
    rw [hdiff, Real.cos_add_int_mul_two_pi]
  have hsin_eq : Real.sin (φ + (k : ℝ) * (2 * δ)) = Real.sin ψ := by
    have hdiff : ψ = φ + (k : ℝ) * (2 * δ) + (m : ℝ) * (2 * Real.pi) := by
      dsimp [ψ, φ']; ring
    rw [hdiff, Real.sin_add_int_mul_two_pi]
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  have hsector_cond : ∀ y : E, ∀ t : ℝ,
      Real.pi / 2 - δ ≤ t → t ≤ Real.pi / 2 →
      ⟪u₁, y⟫_ℝ = r * Real.cos t → ⟪u₂, y⟫_ℝ = r * Real.sin t →
      0 ≤ ⟪a, y⟫_ℝ ∧ 0 ≤ ⟪b, y⟫_ℝ := by
    intro y t ht1 ht2 hy1 hy2
    have ht_lo : -(Real.pi / 2) ≤ t := by dsimp [δ] at *; linarith
    have hc1 : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨ht_lo, ht2⟩
    have hc2 : 0 ≤ Real.cos (t - θ₀) := by
      have h1 : t - θ₀ = (t + δ) - Real.pi := by dsimp [δ]; ring
      have h2 : Real.cos (t + δ - Real.pi) = -Real.cos (t + δ) := Real.cos_sub_pi _
      rw [h1, h2]
      have h3 : Real.pi / 2 ≤ t + δ := by linarith
      have h4 : t + δ ≤ Real.pi + Real.pi / 2 := by dsimp [δ]; linarith
      have hc_neg : Real.cos (t + δ) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le h3 h4
      linarith
    have ha_eq : a = ‖a‖ • u₁ := by
      dsimp [u₁]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ha0), one_smul]
    have hb_eq : b = ‖b‖ • bhat := by
      dsimp [bhat]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb0), one_smul]
    have hin_a : ⟪a, y⟫_ℝ = ‖a‖ * (r * Real.cos t) := by
      nth_rw 1 [ha_eq]
      rw [inner_smul_left, hy1]
      simp
    have hin_b : ⟪b, y⟫_ℝ = ‖b‖ * (r * Real.cos (t - θ₀)) := by
      nth_rw 1 [hb_eq]
      rw [inner_smul_left]
      simp only [starRingEnd_apply, star_trivial]
      congr 1
      nth_rw 1 [hbhat_eq]
      rw [inner_add_left]
      have hb1y : ⟪b₁ • u₁, y⟫_ℝ = b₁ * ⟪u₁, y⟫_ℝ := by
        rw [inner_smul_left]; simp
      have hb2y : ⟪b₂ • u₂, y⟫_ℝ = b₂ * ⟪u₂, y⟫_ℝ := by
        rw [inner_smul_left]; simp
      rw [hb1y, hb2y, hy1, hy2, ← hcos_θ₀, ← hsin_θ₀, Real.cos_sub]
      ring
    rw [hin_a, hin_b]
    exact ⟨mul_nonneg (norm_nonneg _) (mul_nonneg hr_nonneg hc1),
      mul_nonneg (norm_nonneg _) (mul_nonneg hr_nonneg hc2)⟩
  by_cases hψ : ψ ≤ Real.pi / 2
  · obtain ⟨h1, h2⟩ := hstepL_eval k
    rw [hcos_eq] at h1
    rw [hsin_eq] at h2
    obtain ⟨ha_pos, hb_pos⟩ := hsector_cond _ ψ hlow hψ h1 h2
    refine ⟨stepL k, ?_, hstepL_mem k, ha_pos, hb_pos⟩
    rw [hstepL_len k]
    omega
  · push Not at hψ
    obtain ⟨h1, h2⟩ := hstepL_eval k
    rw [hcos_eq] at h1
    rw [hsin_eq] at h2
    obtain ⟨ha1, ha2⟩ := hstep_a (wordEval n (stepL k) z) ψ h1 h2
    have hlow' : Real.pi / 2 - δ ≤ Real.pi - ψ := by linarith
    have hhigh' : Real.pi - ψ ≤ Real.pi / 2 := by linarith
    obtain ⟨ha_pos, hb_pos⟩ := hsector_cond _ (Real.pi - ψ) hlow' hhigh' ha1 ha2
    refine ⟨stepL k ++ [i₀], ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_singleton, hstepL_len k]
      omega
    · intro i hi
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | rfl
      · exact hstepL_mem k i hi
      · left; rfl
    · rw [wordEval_append, wordEval_cons, wordEval_nil]
      exact ha_pos
    · rw [wordEval_append, wordEval_cons, wordEval_nil]
      exact hb_pos

private theorem main_proved :
    ∀ n : Fin 3 → E, LinearIndependent ℝ n →
      ∃ s : ℕ → Fin 3, (⋃ k : ℕ, region n s k) = Metric.sphere (0 : E) 1 := by
  intro n hn
  refine ⟨cyc, ?_⟩
  apply Set.Subset.antisymm
  · rw [Set.iUnion_subset_iff]
    intro k
    induction k with
    | zero =>
      intro x hx
      simpa [region, dist_zero_right] using hx.1
    | succ k ih =>
      intro x hx
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact ih hx
      · have hy' := ih hy
        simp only [Metric.mem_sphere, dist_zero_right] at hy' ⊢
        rw [(Submodule.span ℝ ({n (cyc k)} : Set E)).orthogonal.reflection.norm_map y]
        exact hy'
  · intro x hx
    simp only [Metric.mem_sphere, dist_zero_right] at hx
    let O : Set E := {y | ∃ L : List (Fin 3), y = wordEval n L x}
    have hO_sub : O ⊆ Metric.sphere (0 : E) 1 := by
      rintro y ⟨L, rfl⟩
      simp only [Metric.mem_sphere, dist_zero_right, (wordEval n L).norm_map]
      exact hx
    let K : Set E := closure O
    have hK_compact : IsCompact K :=
      (isCompact_sphere (0 : E) 1).of_isClosed_subset isClosed_closure
        (Metric.isClosed_sphere.closure_subset_iff.mpr hO_sub)
    have hK_ne : K.Nonempty := ⟨x, subset_closure ⟨[], rfl⟩⟩
    obtain ⟨c, hc⟩ := exists_pos_dual n hn
    obtain ⟨y₀, hy₀_K, hy₀_max⟩ :=
      hK_compact.exists_isMaxOn hK_ne
        (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).continuousOn
    have hy₀_sphere : ‖y₀‖ = 1 := by
      have hsub : K ⊆ Metric.sphere (0 : E) 1 :=
        Metric.isClosed_sphere.closure_subset_iff.mpr hO_sub
      simpa [dist_zero_right] using hsub hy₀_K
    have hy₀_mem : ∀ i : Fin 3, 0 ≤ ⟪n i, y₀⟫_ℝ := by
      intro i
      by_contra hneg
      push Not at hneg
      have hrefl_K : reflOp (n i) y₀ ∈ K := by
        have hcont : Continuous (fun y => reflOp (n i) y) := (reflOp (n i)).continuous
        have him : (fun y => reflOp (n i) y) '' O ⊆ O := by
          rintro _ ⟨_, ⟨L, rfl⟩, rfl⟩
          exact ⟨L ++ [i], by rw [wordEval_append, wordEval_cons, wordEval_nil]⟩
        have hcl := image_closure_subset_closure_image (s := O) hcont
        have hmem : reflOp (n i) y₀ ∈ closure ((fun y => reflOp (n i) y) '' O) :=
          hcl ⟨y₀, hy₀_K, rfl⟩
        exact (isClosed_closure.closure_subset_iff.mpr (him.trans subset_closure)) hmem
      have hgt : ⟪c, y₀⟫_ℝ < ⟪c, reflOp (n i) y₀⟫_ℝ := by
        rw [reflOp_apply (n i) y₀ (hn.ne_zero i), inner_sub_right, inner_smul_right]
        have hcn : ⟪c, n i⟫_ℝ = 1 := by rw [real_inner_comm, hc i]
        rw [hcn, mul_one]
        have hnorm : 0 < ‖n i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hn.ne_zero i))
        have hpos : 0 < -(2 * ⟪n i, y₀⟫_ℝ / ‖n i‖ ^ 2) := by
          have : 2 * ⟪n i, y₀⟫_ℝ / ‖n i‖ ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hnorm
          linarith
        linarith
      exact not_lt_of_ge (hy₀_max hrefl_K) hgt
    have hnot_all_zero : ∃ i : Fin 3, 0 < ⟪n i, y₀⟫_ℝ := by
      by_contra hall
      push Not at hall
      have h0 : ∀ i : Fin 3, ⟪n i, y₀⟫_ℝ = 0 := fun i =>
        le_antisymm (hall i) (hy₀_mem i)
      have hspan : Submodule.span ℝ (Set.range n) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hn, Fintype.card_fin]
        exact (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm
      have hperp : ∀ w ∈ Submodule.span ℝ (Set.range n), ⟪w, y₀⟫_ℝ = 0 := by
        intro w hw
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
        · rintro _ ⟨i, rfl⟩; exact h0 i
        · exact inner_zero_left _
        · intro u v _ _ hu hv; rw [inner_add_left, hu, hv, add_zero]
        · intro r u _ hu; rw [inner_smul_left, hu, mul_zero]
      have hy0_zero : y₀ = 0 := inner_self_eq_zero.mp (hperp y₀ (by rw [hspan]; trivial))
      rw [hy0_zero, norm_zero] at hy₀_sphere
      linarith
    let Z : Finset (Fin 3) := Finset.univ.filter (fun i => ⟪n i, y₀⟫_ℝ = 0)
    have hZ_card : Z.card ≤ 2 := by
      rcases hnot_all_zero with ⟨k, hk⟩
      have hk_not : k ∉ Z := by simp [Z, hk.ne']
      have hsub : Z ⊆ Finset.univ.erase k := fun i hi =>
        Finset.mem_erase.mpr ⟨fun heq => hk_not (heq ▸ hi), Finset.mem_univ i⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at this
      exact this
    have hex_fin : ∃ L : List (Fin 3), wordEval n L x ∈ region n cyc 0 := by
      have hex_word : ∃ L : List (Fin 3),
          (∀ i : Fin 3, 0 ≤ ⟪n i, wordEval n L x⟫_ℝ) := by
        by_cases h0 : Z.card = 0
        · have hpos : ∀ i : Fin 3, 0 < ⟪n i, y₀⟫_ℝ := fun i => by
            have hi : i ∉ Z := by rw [Finset.card_eq_zero.mp h0]; simp
            simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact lt_of_le_of_ne (hy₀_mem i) (Ne.symm hi)
          let U : Set E := {z | ∀ i : Fin 3, 0 < ⟪n i, z⟫_ℝ}
          have hU_open : IsOpen U := by
            have hU_eq : U = ⋂ i : Fin 3, (fun z : E => ⟪n i, z⟫_ℝ) ⁻¹' Set.Ioi 0 := by
              ext z; simp [U]
            rw [hU_eq]
            exact isOpen_iInter_of_finite fun i =>
              isOpen_Ioi.preimage (continuous_const.inner continuous_id)
          have hy₀_U : y₀ ∈ U := hpos
          obtain ⟨z, ⟨hzU, L, rfl⟩⟩ := mem_closure_iff.mp hy₀_K U hU_open hy₀_U
          exact ⟨L, fun i => (hzU i).le⟩
        · by_cases h1 : Z.card = 1
          · obtain ⟨i₀, hZ1⟩ := Finset.card_eq_one.mp h1
            have hi₀ : ⟪n i₀, y₀⟫_ℝ = 0 := by
              have hmem : i₀ ∈ Z := by rw [hZ1]; simp
              simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              exact hmem
            have hpos : ∀ j : Fin 3, j ≠ i₀ → 0 < ⟪n j, y₀⟫_ℝ := fun j hj => by
              have hjZ : j ∉ Z := by rw [hZ1]; simp [hj]
              simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hjZ
              exact lt_of_le_of_ne (hy₀_mem j) (Ne.symm hjZ)
            have hrefl_y₀ : reflOp (n i₀) y₀ = y₀ := by
              rw [reflOp_apply (n i₀) y₀ (hn.ne_zero i₀), hi₀, mul_zero, zero_div, zero_smul,
                sub_zero]
            let U : Set E := {z | ∀ j : Fin 3, j ≠ i₀ →
              0 < ⟪n j, z⟫_ℝ ∧ 0 < ⟪n j, reflOp (n i₀) z⟫_ℝ}
            have hU_open : IsOpen U := by
              have hU_eq : U = ⋂ (j : Fin 3) (_ : j ≠ i₀),
                  ((fun z : E => ⟪n j, z⟫_ℝ) ⁻¹' Set.Ioi 0) ∩
                  ((fun z : E => ⟪n j, reflOp (n i₀) z⟫_ℝ) ⁻¹' Set.Ioi 0) := by
                ext z; simp [U]
              rw [hU_eq]
              refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => ?_
              exact (isOpen_Ioi.preimage (continuous_const.inner continuous_id)).inter
                (isOpen_Ioi.preimage (continuous_const.inner (reflOp (n i₀)).continuous))
            have hy₀_U : y₀ ∈ U := fun j hj => by
              rw [hrefl_y₀]
              exact ⟨hpos j hj, hpos j hj⟩
            obtain ⟨z, ⟨hzU, L, rfl⟩⟩ := mem_closure_iff.mp hy₀_K U hU_open hy₀_U
            by_cases hzi : 0 ≤ ⟪n i₀, wordEval n L x⟫_ℝ
            · refine ⟨L, fun i => ?_⟩
              by_cases hi : i = i₀
              · subst hi; exact hzi
              · exact (hzU i hi).1.le
            · push Not at hzi
              refine ⟨L ++ [i₀], fun i => ?_⟩
              rw [wordEval_append, wordEval_cons, wordEval_nil]
              by_cases hi : i = i₀
              · subst hi
                rw [reflOp_apply (n i) _ (hn.ne_zero i), inner_sub_right, inner_smul_right,
                  real_inner_self_eq_norm_sq]
                have hni0 : ‖n i‖ ≠ 0 := norm_ne_zero_iff.mpr (hn.ne_zero i)
                have heq : ⟪n i, wordEval n L x⟫_ℝ -
                    (2 * ⟪n i, wordEval n L x⟫_ℝ / ‖n i‖ ^ 2) * ‖n i‖ ^ 2 =
                    -⟪n i, wordEval n L x⟫_ℝ := by
                  field_simp [hni0]; ring
                rw [heq]
                linarith
              · exact (hzU i hi).2.le
          · have h2 : Z.card = 2 := by omega
            rcases hnot_all_zero with ⟨k, hk_pos⟩
            have hk_not : k ∉ Z := by simp [Z, hk_pos.ne']
            have hZ_eq : Z = Finset.univ.erase k := by
              apply Finset.eq_of_subset_of_card_le
              · intro i hi
                exact Finset.mem_erase.mpr ⟨fun heq => hk_not (heq ▸ hi), Finset.mem_univ i⟩
              · rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin, h2]
            have hex_pair : ∃ i₀ i₁ : Fin 3, i₀ ≠ i₁ ∧ i₀ ∈ Z ∧ i₁ ∈ Z ∧
                ∀ j : Fin 3, j = k ∨ j = i₀ ∨ j = i₁ := by
              fin_cases k
              · refine ⟨1, 2, by decide, ?_, ?_, fun j => by fin_cases j <;> simp⟩ <;>
                  rw [hZ_eq] <;> decide
              · refine ⟨0, 2, by decide, ?_, ?_, fun j => by fin_cases j <;> simp⟩ <;>
                  rw [hZ_eq] <;> decide
              · refine ⟨0, 1, by decide, ?_, ?_, fun j => by fin_cases j <;> simp⟩ <;>
                  rw [hZ_eq] <;> decide
            rcases hex_pair with ⟨i₀, i₁, hne, hi₀_Z, hi₁_Z, hpart⟩
            have hi₀_0 : ⟪n i₀, y₀⟫_ℝ = 0 := by
              simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀_Z; exact hi₀_Z
            have hi₁_0 : ⟪n i₁, y₀⟫_ℝ = 0 := by
              simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁_Z; exact hi₁_Z
            obtain ⟨M, hsec⟩ := sector_2d hn i₀ i₁ hne
            let δ : ℝ := ⟪n k, y₀⟫_ℝ / (‖n k‖ + 1)
            have hδ : 0 < δ := div_pos hk_pos (by positivity)
            obtain ⟨z, ⟨hz_ball, L₁, rfl⟩⟩ :=
              mem_closure_iff.mp hy₀_K (Metric.ball y₀ δ) Metric.isOpen_ball
                (Metric.mem_ball_self hδ)
            obtain ⟨L₂, _, hL₂_mem, hL₂_0, hL₂_1⟩ := hsec (wordEval n L₁ x)
            have hfix_gen : ∀ L : List (Fin 3), (∀ i ∈ L, i = i₀ ∨ i = i₁) →
                wordEval n L y₀ = y₀ := by
              intro L hL
              induction L with
              | nil => rfl
              | cons i L ih =>
                rw [wordEval_cons]
                have hi0 : ⟪n i, y₀⟫_ℝ = 0 := by
                  rcases hL i (by simp) with rfl | rfl
                  · exact hi₀_0
                  · exact hi₁_0
                have hri : reflOp (n i) y₀ = y₀ := by
                  rw [reflOp_apply (n i) y₀ (hn.ne_zero i), hi0, mul_zero, zero_div, zero_smul,
                    sub_zero]
                rw [hri]
                exact ih (fun j hj => hL j (by simp [hj]))
            have hL₂_fix : wordEval n L₂ y₀ = y₀ := hfix_gen L₂ hL₂_mem
            have hk_pos_z : 0 ≤ ⟪n k, wordEval n L₂ (wordEval n L₁ x)⟫_ℝ := by
              have hdiff : |⟪n k, wordEval n L₂ (wordEval n L₁ x)⟫_ℝ - ⟪n k, y₀⟫_ℝ| ≤
                  ‖n k‖ * dist (wordEval n L₁ x) y₀ := by
                nth_rw 1 [← hL₂_fix]
                rw [← inner_sub_right, ← LinearIsometryEquiv.map_sub]
                calc
                  |⟪n k, wordEval n L₂ (wordEval n L₁ x - y₀)⟫_ℝ|
                      ≤ ‖n k‖ * ‖wordEval n L₂ (wordEval n L₁ x - y₀)‖ :=
                    abs_real_inner_le_norm _ _
                  _ = ‖n k‖ * ‖wordEval n L₁ x - y₀‖ := by
                    rw [(wordEval n L₂).norm_map]
                  _ = ‖n k‖ * dist (wordEval n L₁ x) y₀ := by rw [dist_eq_norm]
              have hlt : ‖n k‖ * dist (wordEval n L₁ x) y₀ < ⟪n k, y₀⟫_ℝ := by
                have hball : dist (wordEval n L₁ x) y₀ < δ := hz_ball
                have h1 : ‖n k‖ * dist (wordEval n L₁ x) y₀ ≤ ‖n k‖ * δ :=
                  mul_le_mul_of_nonneg_left hball.le (norm_nonneg _)
                have h2 : ‖n k‖ * δ < ⟪n k, y₀⟫_ℝ := by
                  dsimp [δ]
                  have hden : 0 < ‖n k‖ + 1 := by positivity
                  have hlt1 : ‖n k‖ < ‖n k‖ + 1 := by linarith
                  calc
                    ‖n k‖ * (⟪n k, y₀⟫_ℝ / (‖n k‖ + 1))
                        = (‖n k‖ / (‖n k‖ + 1)) * ⟪n k, y₀⟫_ℝ := by ring
                    _ < 1 * ⟪n k, y₀⟫_ℝ := by
                      refine mul_lt_mul_of_pos_right ?_ hk_pos
                      rw [div_lt_one hden]
                      exact hlt1
                    _ = ⟪n k, y₀⟫_ℝ := one_mul _
                by_cases hnk : ‖n k‖ = 0
                · simp [hnk, hk_pos]
                · have hpos_nk : 0 < ‖n k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnk)
                  have h1' : ‖n k‖ * dist (wordEval n L₁ x) y₀ < ‖n k‖ * δ :=
                    mul_lt_mul_of_pos_left hball hpos_nk
                  linarith
              have hle_abs := (abs_le.mp (hdiff.trans hlt.le)).1
              linarith
            refine ⟨L₁ ++ L₂, fun j => ?_⟩
            rw [wordEval_append]
            rcases hpart j with rfl | rfl | rfl
            · exact hk_pos_z
            · exact hL₂_0
            · exact hL₂_1
      rcases hex_word with ⟨L, hL⟩
      refine ⟨L, ?_, hL⟩
      rw [(wordEval n L).norm_map]
      exact hx
    rcases hex_fin with ⟨L, hL_mem⟩
    refine Set.mem_iUnion.mpr ⟨3 * L.reverse.length, ?_⟩
    have hx_eq : x = wordEval n L.reverse (wordEval n L x) := (wordEval_inv n L x).symm
    rw [hx_eq]
    exact wordEval_mem_region n L.reverse _ hL_mem

end OMA.Proof_mo_78157

theorem OMA.solution : type_of% @OMA.S_mo_78157.main :=
  OMA.Proof_mo_78157.main_proved
