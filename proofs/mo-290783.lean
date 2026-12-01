import OMAStatements.S_mo_290783

open Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder

namespace Mo290783Proof

private lemma frobenius_norm_sq_eq_re_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = (Matrix.trace (Aᴴ * A)).re := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hnonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [Real.sq_sqrt hnonneg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Real.rpow_two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hcm : (star (A j i) * A j i).re = Complex.normSq (A j i) := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rw [hcm, Complex.normSq_eq_norm_sq]

private lemma frobenius_norm_mul_unitary_left {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℂ)
    (hU : Uᴴ * U = 1) : ‖U * A‖ = ‖A‖ := by
  have hsq : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma frobenius_norm_mul_unitary_right {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U * Uᴴ = 1) : ‖A * U‖ = ‖A‖ := by
  have hsq : ‖A * U‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_re_trace, frobenius_norm_sq_eq_re_trace,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm Uᴴ _,
      ← Matrix.mul_assoc, Matrix.mul_assoc (Aᴴ * A) U Uᴴ, hU, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma card_bound (n : ℕ) :
    ∃ M : ℕ, ∀ G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ),
      Finite G → IsSimpleGroup G → (¬ ∀ x y : G, x * y = y * x) →
        Nat.card G ≤ M := by
  classical
  have : Module.Finite ℝ (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (Module.Finite ℝ (Fin n → Fin n → ℂ))
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℝ _
  have hcompact : IsCompact (Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) (Real.sqrt n)) :=
    isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hcompact.elim_finite_subcover
    (fun c : Matrix (Fin n) (Fin n) ℂ => Metric.ball c (1 / 4 : ℝ))
    (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self (by norm_num)⟩)
  refine ⟨C.card, fun G hfin hsimple hnonab => ?_⟩
  let _ : Fintype G := Fintype.ofFinite G
  let mat : G → Matrix (Fin n) (Fin n) ℂ :=
    fun g => ((g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
  have hmat_inj : Function.Injective mat := by
    intro a b hab
    exact Subtype.ext (Units.ext hab)
  have hmat_one : mat 1 = 1 := rfl
  have hmat_mul : ∀ a b : G, mat (a * b) = mat a * mat b := fun a b => rfl
  let H : Matrix (Fin n) (Fin n) ℂ := ∑ g : G, (mat g)ᴴ * mat g
  have hH_herm : H.IsHermitian := by
    change Hᴴ = H
    simp only [H, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hH_posdef : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_herm fun x hx => ?_
    have hterm : ∀ g : G, 0 ≤ star x ⬝ᵥ (((mat g)ᴴ * mat g) *ᵥ x) := fun g =>
      (Matrix.posSemidef_conjTranspose_mul_self (mat g)).dotProduct_mulVec_nonneg x
    have h1 : 0 < star x ⬝ᵥ (((mat (1 : G))ᴴ * mat (1 : G)) *ᵥ x) := by
      rw [hmat_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_mulVec]
      exact Matrix.dotProduct_star_self_pos_iff.mpr hx
    have hsum : star x ⬝ᵥ (H *ᵥ x) = ∑ g : G, star x ⬝ᵥ (((mat g)ᴴ * mat g) *ᵥ x) := by
      simp only [H, Matrix.sum_mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    rw [hsum]
    have hle : star x ⬝ᵥ (((mat (1 : G))ᴴ * mat (1 : G)) *ᵥ x) ≤
        ∑ g : G, star x ⬝ᵥ (((mat g)ᴴ * mat g) *ᵥ x) :=
      Finset.single_le_sum (fun g _ => hterm g) (Finset.mem_univ (1 : G))
    exact lt_of_lt_of_le h1 hle
  have hH_inv : ∀ g : G, (mat g)ᴴ * H * mat g = H := by
    intro g
    simp only [H, Matrix.mul_sum, Matrix.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => ?_
    change (mat g)ᴴ * ((mat h)ᴴ * mat h) * mat g = (mat (h * g))ᴴ * mat (h * g)
    rw [hmat_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  let U : Matrix (Fin n) (Fin n) ℂ := hH_herm.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 :=
    Unitary.coe_mul_star_self hH_herm.eigenvectorUnitary
  have hUstarU : Uᴴ * U = 1 :=
    Unitary.coe_star_mul_self hH_herm.eigenvectorUnitary
  let ev := hH_herm.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hH_posdef.eigenvalues_pos
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (Real.sqrt (ev i) : ℂ)
  let Dinv : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((Real.sqrt (ev i))⁻¹ : ℂ)
  have hDD : D * D = diagonal (RCLike.ofReal ∘ ev) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D, Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply]
      calc (↑(Real.sqrt (ev i)) : ℂ) * ↑(Real.sqrt (ev i))
        _ = ↑(Real.sqrt (ev i) * Real.sqrt (ev i)) := (Complex.ofReal_mul _ _).symm
        _ = ↑(ev i) := congrArg Complex.ofReal (Real.mul_self_sqrt (hev_pos i).le)
    · simp [D, hij]
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
      simp [D, Dinv, hne]
    · simp [D, Dinv, hij]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hne : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
      simp [D, Dinv, hne]
    · simp [D, Dinv, hij]
  have hD_herm : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D]
    · simp [D, hij, Ne.symm hij]
  have hDinv_herm : Dinvᴴ = Dinv := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Dinv]
    · simp [Dinv, hij, Ne.symm hij]
  let R : Matrix (Fin n) (Fin n) ℂ := U * D * Uᴴ
  let Rinv : Matrix (Fin n) (Fin n) ℂ := U * Dinv * Uᴴ
  have hRR : R * R = H := by
    calc R * R = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [R, Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by rw [hDD]
      _ = H := by
        conv_rhs => rw [hH_herm.spectral_theorem]
        rfl
  have hRRinv : R * Rinv = 1 := by
    calc R * Rinv = U * D * (Uᴴ * U) * Dinv * Uᴴ := by simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (D * Dinv) * Uᴴ := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hUU]
  have hRinvR : Rinv * R = 1 := by
    calc Rinv * R = U * Dinv * (Uᴴ * U) * D * Uᴴ := by simp only [R, Rinv, Matrix.mul_assoc]
      _ = U * (Dinv * D) * Uᴴ := by rw [hUstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDinvD, Matrix.mul_one, hUU]
  have hR_herm : Rᴴ = R := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm,
      Matrix.mul_assoc]
  have hRinv_herm : Rinvᴴ = Rinv := by
    simp only [Rinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDinv_herm,
      Matrix.mul_assoc]
  let φ : G →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun g => R * mat g * Rinv
      map_one' := by rw [hmat_one, Matrix.mul_one, hRRinv]
      map_mul' := fun a b => by
        rw [hmat_mul]
        calc R * (mat a * mat b) * Rinv
          _ = R * mat a * (Rinv * R) * mat b * Rinv := by
            rw [hRinvR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = (R * mat a * Rinv) * (R * mat b * Rinv) := by simp only [Matrix.mul_assoc] }
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    apply hmat_inj
    have h1 := congrArg (fun M => Rinv * M * R) hab
    dsimp [φ] at h1
    simp only [Matrix.mul_assoc, hRinvR, Matrix.mul_one] at h1
    rw [← Matrix.mul_assoc Rinv R (mat a), ← Matrix.mul_assoc Rinv R (mat b),
      hRinvR, Matrix.one_mul, Matrix.one_mul] at h1
    exact h1
  have hφ_unit_left : ∀ g : G, (φ g)ᴴ * φ g = 1 := by
    intro g
    dsimp [φ]
    simp only [Matrix.conjTranspose_mul, hR_herm, hRinv_herm, Matrix.mul_assoc]
    calc Rinv * ((mat g)ᴴ * (R * (R * (mat g * Rinv))))
      _ = Rinv * ((mat g)ᴴ * (R * R) * mat g) * Rinv := by simp only [Matrix.mul_assoc]
      _ = Rinv * ((mat g)ᴴ * H * mat g) * Rinv := by rw [hRR]
      _ = Rinv * H * Rinv := by rw [hH_inv g]
      _ = Rinv * (R * R) * Rinv := by rw [hRR]
      _ = (Rinv * R) * (R * Rinv) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hRinvR, hRRinv, Matrix.mul_one]
  have hφ_unit_right : ∀ g : G, φ g * (φ g)ᴴ = 1 := by
    intro g
    have h1 : φ g * (φ g)ᴴ = φ g * ((φ g)ᴴ * (φ g * φ g⁻¹)) := by
      rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    rw [h1, ← Matrix.mul_assoc (φ g) (φ g)ᴴ _, ← Matrix.mul_assoc _ _ (φ g⁻¹)]
    calc φ g * (φ g)ᴴ * φ g * φ g⁻¹
      _ = φ g * ((φ g)ᴴ * φ g) * φ g⁻¹ := by simp only [Matrix.mul_assoc]
      _ = φ g * 1 * φ g⁻¹ := by rw [hφ_unit_left g]
      _ = φ (g * g⁻¹) := by rw [Matrix.mul_one, map_mul]
      _ = 1 := by rw [mul_inv_cancel, map_one]
  let Sset : Set G := {g : G | ‖φ g - 1‖ < 1 / 2}
  let K : Subgroup G := Subgroup.closure Sset
  have hK_norm : K.Normal := by
    refine ⟨fun g hg h => ?_⟩
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      refine Subgroup.subset_closure ?_
      show ‖φ (h * x * h⁻¹) - 1‖ < 1 / 2
      have heq : φ (h * x * h⁻¹) - 1 = φ h * (φ x - 1) * φ h⁻¹ := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, ← map_mul, ← map_mul, ← map_mul,
          mul_inv_cancel, map_one]
      rw [heq, frobenius_norm_mul_unitary_right _ _ (hφ_unit_right h⁻¹),
        frobenius_norm_mul_unitary_left _ _ (hφ_unit_left h)]
      exact hx
    | one => simp [K.one_mem]
    | mul x y _ _ ihx ihy =>
      have hconj : h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) := by group
      rw [hconj]
      exact K.mul_mem ihx ihy
    | inv x _ ihx =>
      have hconj : h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ := by group
      rw [hconj]
      exact K.inv_mem ihx
  have hS_trivial : ∀ g : G, ‖φ g - 1‖ < 1 / 2 → g = 1 := by
    by_contra hnot
    push Not at hnot
    let T : Finset G := Finset.univ.filter fun g : G => g ≠ 1 ∧ ‖φ g - 1‖ < 1 / 2
    have hT : T.Nonempty := by
      obtain ⟨g, hg1, hg2⟩ := hnot
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg2, hg1⟩⟩
    obtain ⟨a, haT, ha_min⟩ := Finset.exists_min_image T (fun g => ‖φ g - 1‖) hT
    have ha_mem := Finset.mem_filter.mp haT
    have ha_ne : a ≠ 1 := ha_mem.2.1
    have ha_pos : 0 < ‖φ a - 1‖ := by
      rw [norm_pos_iff, sub_ne_zero]
      intro h1
      exact ha_ne (hφ_inj (h1.trans (map_one φ).symm))
    have ha_comm : ∀ b ∈ Sset, a * b = b * a := by
      intro b hb
      by_cases hb1 : b = 1
      · simp [hb1]
      have hcomm_eq : φ (a * b * a⁻¹ * b⁻¹) - 1 =
          ((φ a - 1) * (φ b - 1) - (φ b - 1) * (φ a - 1)) * φ (a⁻¹ * b⁻¹) := by
        have hinv : φ a * φ b * φ (a⁻¹ * b⁻¹) = φ (a * b * a⁻¹ * b⁻¹) := by
          simp only [map_mul, mul_assoc]
        have hba : φ b * φ a * φ (a⁻¹ * b⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, mul_assoc b a (a⁻¹ * b⁻¹), ← mul_assoc a a⁻¹ b⁻¹,
            mul_inv_cancel, one_mul, mul_inv_cancel, map_one]
        calc φ (a * b * a⁻¹ * b⁻¹) - 1
          _ = (φ a * φ b - φ b * φ a) * φ (a⁻¹ * b⁻¹) := by
            rw [Matrix.sub_mul, hinv, hba]
          _ = ((φ a - 1) * (φ b - 1) - (φ b - 1) * (φ a - 1)) * φ (a⁻¹ * b⁻¹) := by
            congr 1
            noncomm_ring
      have hnorm_lt : ‖φ (a * b * a⁻¹ * b⁻¹) - 1‖ < ‖φ a - 1‖ := by
        rw [hcomm_eq, frobenius_norm_mul_unitary_right _ _ (hφ_unit_right (a⁻¹ * b⁻¹))]
        calc ‖(φ a - 1) * (φ b - 1) - (φ b - 1) * (φ a - 1)‖
          _ ≤ ‖(φ a - 1) * (φ b - 1)‖ + ‖(φ b - 1) * (φ a - 1)‖ := norm_sub_le _ _
          _ ≤ ‖φ a - 1‖ * ‖φ b - 1‖ + ‖φ b - 1‖ * ‖φ a - 1‖ :=
            add_le_add (Matrix.frobenius_norm_mul _ _) (Matrix.frobenius_norm_mul _ _)
          _ = 2 * ‖φ b - 1‖ * ‖φ a - 1‖ := by ring
          _ < 1 * ‖φ a - 1‖ := by
            have hb_lt : 2 * ‖φ b - 1‖ < 1 := by linarith [show ‖φ b - 1‖ < 1 / 2 from hb]
            exact mul_lt_mul_of_pos_right hb_lt ha_pos
          _ = ‖φ a - 1‖ := one_mul _
      have hcomm_S : a * b * a⁻¹ * b⁻¹ ∈ Sset := lt_trans hnorm_lt ha_mem.2.2
      by_cases h1 : a * b * a⁻¹ * b⁻¹ = 1
      · calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
          _ = 1 * (b * a) := by rw [h1]
          _ = b * a := one_mul _
      · exfalso
        have hmem : a * b * a⁻¹ * b⁻¹ ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hcomm_S⟩
        exact absurd (ha_min _ hmem) (not_le.mpr hnorm_lt)
    have hK_eq : K = ⊤ := by
      rcases hK_norm.eq_bot_or_eq_top with hbot | htop
      · exfalso
        have haK : a ∈ K := Subgroup.subset_closure ha_mem.2.2
        rw [hbot] at haK
        exact ha_ne haK
      · exact htop
    have ha_center : a ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have hgK : g ∈ K := hK_eq ▸ Subgroup.mem_top g
      induction hgK using Subgroup.closure_induction with
      | mem x hx => exact (ha_comm x hx).symm
      | one => simp
      | mul x y _ _ ihx ihy => calc x * y * a = x * (y * a) := mul_assoc _ _ _
          _ = x * (a * y) := by rw [ihy]
          _ = x * a * y := (mul_assoc _ _ _).symm
          _ = a * x * y := by rw [ihx]
          _ = a * (x * y) := mul_assoc _ _ _
      | inv x _ ihx =>
        calc x⁻¹ * a = x⁻¹ * (a * x) * x⁻¹ := by group
          _ = x⁻¹ * (x * a) * x⁻¹ := by rw [← ihx]
          _ = a * x⁻¹ := by group
    have hcenter_norm : (Subgroup.center G).Normal :=
      ⟨fun z hz g => Subgroup.mem_center_iff.mpr fun y => by
        have hz1 := (Subgroup.mem_center_iff.mp hz) (g⁻¹ * y * g)
        calc y * (g * z * g⁻¹) = g * ((g⁻¹ * y * g) * z) * g⁻¹ := by group
          _ = g * (z * (g⁻¹ * y * g)) * g⁻¹ := by rw [hz1]
          _ = (g * z * g⁻¹) * y := by group⟩
    have hcenter_top : Subgroup.center G = ⊤ := by
      rcases hcenter_norm.eq_bot_or_eq_top with hbot | htop
      · exfalso
        rw [hbot] at ha_center
        exact ha_ne ha_center
      · exact htop
    apply hnonab
    intro x y
    have hx : x ∈ Subgroup.center G := hcenter_top ▸ Subgroup.mem_top x
    exact ((Subgroup.mem_center_iff.mp hx) y).symm
  have hsep : ∀ g h : G, g ≠ h → (1 / 2 : ℝ) ≤ dist (φ g) (φ h) := by
    intro g h hne
    have hdist : dist (φ g) (φ h) = ‖φ (g⁻¹ * h) - 1‖ := by
      rw [dist_eq_norm]
      have heq : φ g - φ h = -(φ g * (φ (g⁻¹ * h) - 1)) := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← map_mul, mul_inv_cancel_left]
        abel
      rw [heq, norm_neg, frobenius_norm_mul_unitary_left _ _ (hφ_unit_left g)]
    rw [hdist]
    by_contra hlt
    push Not at hlt
    have h1 := hS_trivial (g⁻¹ * h) hlt
    exact hne (by calc g = g * (g⁻¹ * h) := by rw [h1, mul_one]
      _ = h := mul_inv_cancel_left _ _)
  have hball : ∀ g : G, φ g ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℂ) (Real.sqrt n) := by
    intro g
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖φ g‖ = ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ := by
      simpa using frobenius_norm_mul_unitary_left (φ g) 1 (hφ_unit_left g)
    rw [h1]
    have hn1 : (‖(1 : Matrix (Fin n) (Fin n) ℂ)‖₊ : ℝ) = Real.sqrt n := by
      rw [Matrix.frobenius_nnnorm_one]
      simp
    exact le_of_eq hn1
  have hcover : ∀ g : G, ∃ c ∈ C, φ g ∈ Metric.ball c (1 / 4 : ℝ) := by
    intro g
    have hg := hC (hball g)
    simpa only [Set.mem_iUnion, exists_prop] using hg
  choose c hc_mem hc_ball using hcover
  have hc_inj : Function.Injective c := by
    intro g h hgh
    by_contra hne
    have hd1 : (1 / 2 : ℝ) ≤ dist (φ g) (φ h) := hsep g h hne
    have hd2 : dist (φ g) (φ h) < 1 / 2 := by
      calc dist (φ g) (φ h) ≤ dist (φ g) (c g) + dist (c g) (φ h) := dist_triangle _ _ _
        _ = dist (φ g) (c g) + dist (φ h) (c h) := by rw [hgh, dist_comm (c h) (φ h)]
        _ < 1 / 4 + 1 / 4 := add_lt_add (Metric.mem_ball.mp (hc_ball g)) (Metric.mem_ball.mp (hc_ball h))
        _ = 1 / 2 := by norm_num
    linarith
  rw [Nat.card_eq_fintype_card]
  let c' : G → C := fun g => ⟨c g, hc_mem g⟩
  have hc'_inj : Function.Injective c' := fun g h hgh => hc_inj (congrArg Subtype.val hgh)
  exact (Fintype.card_le_of_injective c' hc'_inj).trans (by simp)

private lemma sig_fun_eq {M kH kG : ℕ} {hkH : kH < M + 1} {hkG : kG < M + 1}
    {fH : Fin kH → Fin kH → Fin kH} {fG : Fin kG → Fin kG → Fin kG}
    (h : (⟨⟨kH, hkH⟩, fH⟩ : Σ k : Fin (M + 1), (Fin k → Fin k → Fin k)) = ⟨⟨kG, hkG⟩, fG⟩)
    (hk : kH = kG) (x y : Fin kG) :
    fH (finCongr hk.symm x) (finCongr hk.symm y) = finCongr hk.symm (fG x y) := by
  subst hk
  have h2 : fH = fG := eq_of_heq (Sigma.ext_iff.mp h).2
  subst h2
  rfl

end Mo290783Proof

theorem OMA.solution : type_of% @OMA.S_mo_290783.main := by
  classical
  intro n _
  obtain ⟨M, hM⟩ := Mo290783Proof.card_bound n
  let Sig := Σ k : Fin (M + 1), (Fin k → Fin k → Fin k)
  let Good (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) : Prop :=
    Finite G ∧ IsSimpleGroup G ∧ (¬ ∀ x y : G, x * y = y * x)
  let ft : ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)), Finite G → Fintype G :=
    fun _ h => @Fintype.ofFinite _ h
  let repr (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ)) (hG : Good G) : Sig :=
    letI := ft G hG.1
    let k := Fintype.card G
    have hk : k < M + 1 := Nat.lt_succ_of_le (by simpa [Nat.card_eq_fintype_card] using hM G hG.1 hG.2.1 hG.2.2)
    let e := Fintype.equivFin G
    ⟨⟨k, hk⟩, fun i j => e (e.symm i * e.symm j)⟩
  let S : Set Sig := {σ : Sig | ∃ G, ∃ hG : Good G, repr G hG = σ}
  have hS_fin : S.Finite := Set.toFinite S
  let F := hS_fin.toFinset
  let N := F.card
  let enum := F.equivFin
  refine ⟨N, fun i => Classical.choose ((hS_fin.mem_toFinset.mp (enum.symm i).2)), ?_⟩
  intro G hfin hsimple hnonab
  let hG : Good G := ⟨hfin, hsimple, hnonab⟩
  have hσ_mem : repr G hG ∈ F := hS_fin.mem_toFinset.mpr ⟨G, hG, rfl⟩
  let i : Fin N := enum ⟨repr G hG, hσ_mem⟩
  refine ⟨i, ?_⟩
  have hspec := Classical.choose_spec (hS_fin.mem_toFinset.mp (enum.symm i).2)
  let H₀ := Classical.choose (hS_fin.mem_toFinset.mp (enum.symm i).2)
  let hH₀ : Good H₀ := Classical.choose hspec
  have heq : repr H₀ hH₀ = repr G hG := by
    have h := Classical.choose_spec hspec
    simpa [H₀, hH₀, i, enum] using h
  let _ := ft G hG.1
  let _ := ft H₀ hH₀.1
  have hk_eq : Fintype.card H₀ = Fintype.card G :=
    congrArg (fun s : Sig => s.1.val) heq
  let eG := Fintype.equivFin G
  let eH := Fintype.equivFin H₀
  let castF : Fin (Fintype.card G) ≃ Fin (Fintype.card H₀) := finCongr hk_eq.symm
  let eqv : G ≃ H₀ := (eG.trans castF).trans eH.symm
  refine ⟨{ toEquiv := eqv, map_mul' := fun a b => ?_ }⟩
  have h := Mo290783Proof.sig_fun_eq heq hk_eq (eG a) (eG b)
  dsimp only [repr, castF, eG, eH] at h
  simp only [Equiv.symm_apply_apply] at h
  dsimp only [eqv, castF, eG, eH]
  exact (congrArg eH.symm h.symm).trans (eH.symm_apply_apply _)
