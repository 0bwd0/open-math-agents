import OMAStatements.S_mo_393752
import Mathlib

namespace OMA.MO393752Aux
open Topology Filter

section Vitali
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def rel (e : X) : Setoid X where
  r x y := ∃ q : ℚ, x - y = (q : ℝ) • e
  iseqv := ⟨fun x => ⟨0, by simp⟩,
    fun ⟨q, h⟩ => ⟨-q, by rw [Rat.cast_neg, neg_smul, ← h, neg_sub]⟩,
    fun ⟨q, h⟩ ⟨q', h'⟩ => ⟨q + q', by rw [Rat.cast_add, add_smul, ← h, ← h', sub_add_sub_cancel]⟩⟩

def vit (e : X) : Set X :=
  {x | @Quotient.out X (rel e) (@Quotient.mk X (rel e) x) = x}

theorem vit_cover (e x : X) : ∃ q : ℚ, x - (q : ℝ) • e ∈ vit e := by
  let _ := rel e
  have h : Quotient.out (⟦x⟧ : Quotient (rel e)) ≈ x := Quotient.mk_out x
  obtain ⟨q, hq⟩ := h
  refine ⟨-q, ?_⟩
  have hv : x - ((-q : ℚ) : ℝ) • e = Quotient.out (⟦x⟧ : Quotient (rel e)) := by
    rw [Rat.cast_neg, neg_smul, sub_neg_eq_add, ← hq]; abel
  rw [hv]
  show Quotient.out (⟦Quotient.out (⟦x⟧ : Quotient (rel e))⟧ : Quotient (rel e)) = _
  rw [Quotient.out_eq]

theorem vit_unique (e v w : X) (hv : v ∈ vit e) (hw : w ∈ vit e) (q : ℚ)
    (h : v - w = (q : ℝ) • e) : v = w := by
  let _ := rel e
  have : (⟦v⟧ : Quotient (rel e)) = ⟦w⟧ := Quotient.sound ⟨q, h⟩
  have hv' : Quotient.out (⟦v⟧ : Quotient (rel e)) = v := hv
  have hw' : Quotient.out (⟦w⟧ : Quotient (rel e)) = w := hw
  rw [← hv', ← hw', this]

end Vitali

theorem vit_not_bm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (e : X) (he : e ≠ 0) : ¬ BaireMeasurableSet (vit e) := by
  intro hV
  obtain ⟨U, hU, hVU⟩ := hV.residualEq_isOpen
  let tr : ℚ → X → X := fun q x => x - (q : ℝ) • e
  have trc : ∀ q, Continuous (tr q) := fun q => continuous_id.sub continuous_const
  have tro : ∀ q, IsOpenMap (tr q) := fun q => (Homeomorph.subRight ((q : ℝ) • e)).isOpenMap
  rcases U.eq_empty_or_nonempty with hU0 | ⟨u, hu⟩
  · subst hU0
    have hVm : IsMeagre (vit e) := by
      unfold IsMeagre
      filter_upwards [hVU] with x hx
      show x ∉ vit e
      intro hxv
      have h' : (∅ : Set X) x := hx ▸ hxv
      exact h' 
    have hall : IsMeagre (⋃ q : ℚ, tr q ⁻¹' vit e) :=
      isMeagre_iUnion fun q => hVm.preimage_of_isOpenMap (trc q) (tro q)
    have huniv : (⋃ q : ℚ, tr q ⁻¹' vit e) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨q, hq⟩ := vit_cover e x
      exact Set.mem_iUnion.mpr ⟨q, hq⟩
    rw [huniv] at hall
    have hd := dense_of_mem_residual hall
    obtain ⟨y, hy⟩ := hd.nonempty
    exact hy (Set.mem_univ y)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU u hu
    have hepos : 0 < ‖e‖ := norm_pos_iff.mpr he
    obtain ⟨q, hq0, hqr⟩ : ∃ q : ℚ, 0 < q ∧ (q : ℝ) < r / ‖e‖ := by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (div_pos hr hepos)
      exact ⟨q, by exact_mod_cast h1, h2⟩
    let g : X := (q : ℝ) • e
    have hg0 : g ≠ 0 := smul_ne_zero (by exact_mod_cast hq0.ne') he
    have hug : u + g ∈ U := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by exact_mod_cast hq0)]
      rwa [lt_div_iff₀ hepos] at hqr
    have hW : IsOpen (U ∩ tr q ⁻¹' U) := hU.inter (hU.preimage (trc q))
    have hWne : (U ∩ tr q ⁻¹' U).Nonempty := ⟨u + g, hug, by simp [tr, g, hu]⟩
    have h2 : (tr q ⁻¹' vit e) =ᵇ (tr q ⁻¹' U) :=
      hVU.comp_tendsto (tendsto_residual_of_isOpenMap (trc q) (tro q))
    have h3 := hVU.inter h2
    have hR : {x | (vit e ∩ tr q ⁻¹' vit e) x = (U ∩ tr q ⁻¹' U) x} ∈ residual X := h3
    obtain ⟨x, hxW, hxR⟩ := (dense_of_mem_residual hR).inter_open_nonempty _ hW hWne
    have hxW' : x ∈ vit e ∩ tr q ⁻¹' vit e := by
      have : (vit e ∩ tr q ⁻¹' vit e) x = (U ∩ tr q ⁻¹' U) x := hxR
      show (vit e ∩ tr q ⁻¹' vit e) x
      rw [this]; exact hxW
    have := vit_unique e x (tr q x) hxW'.1 hxW'.2 q (by simp [tr])
    apply hg0
    have h5 : x - g = x := this.symm
    exact sub_eq_self.mp h5

section SOT
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def SOT := H →L[ℂ] H

instance : TopologicalSpace (SOT H) := OMA.S_mo_393752.strong H

def toL (A : SOT H) : H →L[ℂ] H := A

def ofL (A : H →L[ℂ] H) : SOT H := A

def ball (n : ℕ) : Set (SOT H) := {A | ∀ v : H, ‖toL H A v‖ ≤ n * ‖v‖}

theorem ball_closed (n : ℕ) : IsClosed (ball H n) := by
  have : ball H n = ⋂ v : H, {A : SOT H | ‖toL H A v‖ ≤ n * ‖v‖} := by
    ext A; simp [ball]
  rw [this]
  refine isClosed_iInter fun v => isClosed_le ?_ continuous_const
  have h1 : Continuous (fun A : SOT H => fun v : H => toL H A v) := continuous_induced_dom
  exact continuous_norm.comp ((continuous_apply v).comp h1)

theorem ball_interior [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) (n : ℕ) :
    interior (ball H n) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro A hA
  rw [mem_interior] at hA
  obtain ⟨O, hOb, hO, hAO⟩ := hA
  obtain ⟨W, hW, hWO⟩ := isOpen_induced_iff.mp hO
  have hAW : (fun v : H => toL H A v) ∈ W := by rw [← hWO] at hAO; exact hAO
  obtain ⟨I, u, hu, hIW⟩ := isOpen_pi_iff.mp hW _ hAW
  let K : Submodule ℂ H := Submodule.span ℂ (I : Set H)
  have : FiniteDimensional ℂ K := FiniteDimensional.span_finset ℂ I
  have hKt : K ≠ ⊤ := by
    intro hK
    apply hinf
    have : FiniteDimensional ℂ (⊤ : Submodule ℂ H) := hK ▸ (inferInstance : FiniteDimensional ℂ K)
    exact Module.Finite.equiv Submodule.topEquiv
  have hKo : Kᗮ ≠ ⊥ := fun h => hKt (Submodule.orthogonal_eq_bot_iff.mp h)
  obtain ⟨w0, hw0K, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKo
  let w : H := (‖w0‖⁻¹ : ℂ) • w0
  have hw1 : ‖w‖ = 1 := norm_smul_inv_norm hw0
  have hwK : w ∈ Kᗮ := Kᗮ.smul_mem _ hw0K
  let A' : H →L[ℂ] H := toL H A
  let M : ℝ := n + ‖A'‖ + 1
  let C : H →L[ℂ] H := (M : ℂ) • (innerSL ℂ w).smulRight w
  have hC : ∀ v, C v = (M : ℂ) • ((inner ℂ w v) • w) := by
    intro v; simp [C]
  let B : H →L[ℂ] H := A' + C
  have hBO : ofL H B ∈ O := by
    rw [← hWO]
    apply hIW
    intro a ha
    have h0 : inner ℂ w a = 0 :=
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span ha) hwK
    show B a ∈ u a
    have : B a = A' a := by
      show A' a + C a = A' a
      rw [hC, h0]; simp
    rw [this]
    exact (hu a ha).2
  have hBb : ‖B w‖ ≤ n * ‖w‖ := (hOb hBO : ∀ v : H, ‖toL H (ofL H B) v‖ ≤ n * ‖v‖) w
  rw [hw1, mul_one] at hBb
  have hBw : B w = A' w + (M : ℂ) • w := by
    show A' w + C w = _
    rw [hC, inner_self_eq_norm_sq_to_K, hw1]
    simp
  have hAw : ‖A' w‖ ≤ ‖A'‖ := by
    have := A'.le_opNorm w
    rwa [hw1, mul_one] at this
  have hMw : ‖(M : ℂ) • w‖ = M := by
    rw [norm_smul, hw1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htri := norm_sub_norm_le ((M : ℂ) • w) (-(A' w))
  rw [sub_neg_eq_add, norm_neg, add_comm, ← hBw, hMw] at htri
  have : M - ‖A'‖ ≤ n := by linarith
  simp only [M] at this
  linarith

theorem all_bm [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) (s : Set (SOT H)) :
    BaireMeasurableSet s := by
  have hm : IsMeagre (⋃ n : ℕ, ball H n) := isMeagre_iUnion fun n =>
    ((ball_closed H n).isNowhereDense_iff.mpr (ball_interior H hinf n)).isMeagre
  have hsub : s ⊆ ⋃ n : ℕ, ball H n := by
    intro A _
    refine Set.mem_iUnion.mpr ⟨⌈‖toL H A‖⌉₊, fun v => ?_⟩
    exact ((toL H A).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (norm_nonneg v))
  exact (hm.mono hsub).baireMeasurableSet

end SOT

end OMA.MO393752Aux

theorem OMA.solution : type_of% @OMA.S_mo_393752.main := by
  intro H _ _ _ _ hinf heq
  have he : ContinuousLinearMap.id ℂ H ≠ 0 := by
    intro h0
    apply hinf
    have : Subsingleton H := ⟨fun a b => by
      have ha := congrArg (fun T : H →L[ℂ] H => T a) h0
      have hb := congrArg (fun T : H →L[ℂ] H => T b) h0
      simp at ha hb
      rw [ha, hb]⟩
    infer_instance
  have h1 : OMA.MO393752Aux.vit (ContinuousLinearMap.id ℂ H) ∈
      {s | @BaireMeasurableSet (H →L[ℂ] H) (OMA.S_mo_393752.strong H) s} :=
    OMA.MO393752Aux.all_bm H hinf _
  rw [heq] at h1
  exact OMA.MO393752Aux.vit_not_bm _ he h1
