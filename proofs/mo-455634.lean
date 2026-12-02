import OMAStatements.S_mo_455634
import Mathlib

namespace OMA.S_mo_455634.Disp

open unitInterval

noncomputable def toI (x : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one x

lemma toI_val (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : (toI x : ℝ) = x := by
  unfold toI
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]

lemma continuous_toI : Continuous toI := by
  unfold toI
  exact continuous_projIcc

abbrev EE : Type := Bool × unitInterval

def pp : EE → unitInterval := Prod.snd

lemma hur : IsHurewiczFibration pp := by
  refine ⟨continuous_snd, ?_⟩
  intro Y _ H h hH hh hc
  refine ⟨fun z => ((h z.1).1, H z), ?_, ?_, ?_⟩
  · exact (continuous_fst.comp (hh.comp continuous_fst)).prodMk hH
  · intro y
    exact Prod.ext rfl (hc y).symm
  · intro z
    rfl

noncomputable def gg (a : EE) : ℝ := (if a.1 then 0 else 1) * (a.2 : ℝ)

lemma gg_cont : Continuous gg := by
  unfold gg
  exact ((continuous_of_discreteTopology (f := fun b : Bool => if b then (0:ℝ) else 1)).comp
    continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

noncomputable def ff : SP 2 EE → ℝ :=
  Quotient.lift (fun x : Fin 2 → EE => ∑ i, gg (x i)) (by
    rintro a b ⟨τ, rfl⟩
    exact (Equiv.sum_comp τ (fun i => gg (a i))).symm)

lemma ff_cont : Continuous ff := by
  unfold ff
  apply Continuous.quotient_lift
  exact continuous_finsetSum _ fun i _ => gg_cont.comp (continuous_apply i)

lemma ff_mk (x : Fin 2 → EE) : ff (Quotient.mk _ x) = gg (x 0) + gg (x 1) := by
  simp [ff, Fin.sum_univ_two]

lemma fibre (w : SP 2 EE)
    (hw : spMap 2 pp w = Quotient.mk (spSetoid 2 unitInterval) ![0, 1]) :
    ff w = 0 ∨ ff w = 1 := by
  induction w using Quotient.inductionOn with
  | h x =>
  obtain ⟨τ, hτ⟩ := Quotient.exact hw
  have e : ff (Quotient.mk _ x) = gg (x (τ 0)) + gg (x (τ 1)) := by
    unfold ff
    show ∑ i, gg (x i) = _
    rw [← Equiv.sum_comp τ (fun i => gg (x i)), Fin.sum_univ_two]
  have h0 : (x (τ 0)).2 = 0 := by
    have := congrFun hτ 0
    simpa [pp] using this
  have h1 : (x (τ 1)).2 = 1 := by
    have := congrFun hτ 1
    simpa [pp] using this
  rw [e]
  unfold gg
  rw [h0, h1]
  cases (x (τ 1)).1 <;> simp

lemma const01 (φ : unitInterval → ℝ) (hc : Continuous φ) (h : ∀ t, φ t = 0 ∨ φ t = 1) :
    φ 0 = φ 1 := by
  by_contra hne
  rcases h 0 with h0 | h0 <;> rcases h 1 with h1 | h1
  · exact hne (h0.trans h1.symm)
  · obtain ⟨t, ht⟩ := intermediate_value_univ (0 : unitInterval) 1 hc
      (show (1/2 : ℝ) ∈ Set.Icc (φ 0) (φ 1) by rw [h0, h1]; constructor <;> norm_num)
    rcases h t with h2 | h2 <;> rw [h2] at ht <;> norm_num at ht
  · obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hc
      (show (1/2 : ℝ) ∈ Set.Icc (φ 1) (φ 0) by rw [h0, h1]; constructor <;> norm_num)
    rcases h t with h2 | h2 <;> rw [h2] at ht <;> norm_num at ht
  · exact hne (h0.trans h1.symm)

noncomputable def hU (y : Fin 1 → unitInterval) : Fin 2 → EE :=
  ![(false, y 0), (true, symm (y 0))]

noncomputable def HU (z : (Fin 1 → unitInterval) × unitInterval) : Fin 2 → unitInterval :=
  ![toI ((1 - (z.2 : ℝ)) * min (z.1 0 : ℝ) (1 - z.1 0)),
    toI ((z.2 : ℝ) + (1 - (z.2 : ℝ)) * max (z.1 0 : ℝ) (1 - z.1 0))]

lemma hU_cont : Continuous hU := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.prodMk (continuous_apply 0)
  · exact continuous_const.prodMk (continuous_symm.comp (continuous_apply 0))

lemma HU_cont : Continuous HU := by
  have hy : Continuous fun z : (Fin 1 → unitInterval) × unitInterval => (z.1 0 : ℝ) :=
    continuous_subtype_val.comp ((continuous_apply 0).comp continuous_fst)
  have hs : Continuous fun z : (Fin 1 → unitInterval) × unitInterval => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_toI.comp ((continuous_const.sub hs).mul (hy.min (continuous_const.sub hy)))
  · exact continuous_toI.comp (hs.add ((continuous_const.sub hs).mul
      (hy.max (continuous_const.sub hy))))

lemma HU_01 (z : (Fin 1 → unitInterval) × unitInterval)
    (hz : (z.1 0 : ℝ) = 0 ∨ (z.1 0 : ℝ) = 1 ∨ (z.2 : ℝ) = 1) :
    HU z = ![0, 1] := by
  have a : (1 - (z.2 : ℝ)) * min (z.1 0 : ℝ) (1 - z.1 0) = 0 := by
    rcases hz with h | h | h <;> rw [h] <;> norm_num
  have b : (z.2 : ℝ) + (1 - (z.2 : ℝ)) * max (z.1 0 : ℝ) (1 - z.1 0) = 1 := by
    rcases hz with h | h | h <;> rw [h] <;> norm_num
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · show toI ((1 - (z.2 : ℝ)) * min (z.1 0 : ℝ) (1 - z.1 0)) = 0
    rw [a]
    exact Subtype.ext (toI_val 0 le_rfl zero_le_one)
  · show toI ((z.2 : ℝ) + (1 - (z.2 : ℝ)) * max (z.1 0 : ℝ) (1 - z.1 0)) = 1
    rw [b]
    exact Subtype.ext (toI_val 1 zero_le_one le_rfl)

end OMA.S_mo_455634.Disp

open OMA.S_mo_455634 OMA.S_mo_455634.Disp in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_455634.main) := by
  intro hmain
  obtain ⟨_, hS⟩ := hmain EE unitInterval pp hur 2
  let h : (Fin 1 → unitInterval) → SP 2 EE := fun y => Quotient.mk _ (hU y)
  let H : (Fin 1 → unitInterval) × unitInterval → SP 2 unitInterval :=
    fun z => Quotient.mk _ (HU z)
  have hc : Continuous h := continuous_quotient_mk'.comp hU_cont
  have Hc : Continuous H := continuous_quotient_mk'.comp HU_cont
  have compat : ∀ y, spMap 2 pp (h y) = H (y, 0) := by
    intro y
    have hy0 := (y 0).2.1
    have hy1 := (y 0).2.2
    show Quotient.mk _ (pp ∘ hU y) = Quotient.mk _ (HU (y, 0))
    apply Quotient.sound
    rcases le_total (y 0 : ℝ) (1 - y 0) with hle | hle
    · refine ⟨1, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · show y 0 = toI ((1 - ((0 : unitInterval) : ℝ)) * min (y 0 : ℝ) (1 - y 0))
        rw [min_eq_left hle, Set.Icc.coe_zero, sub_zero, one_mul]
        exact Subtype.ext (toI_val _ hy0 hy1).symm
      · show unitInterval.symm (y 0) = toI (((0 : unitInterval) : ℝ) +
          (1 - ((0 : unitInterval) : ℝ)) * max (y 0 : ℝ) (1 - y 0))
        rw [max_eq_right hle, Set.Icc.coe_zero, sub_zero, one_mul, zero_add]
        apply Subtype.ext
        rw [toI_val _ (by linarith) (by linarith)]
        rfl
    · refine ⟨Equiv.swap 0 1, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · simp only [Function.comp_apply, Equiv.swap_apply_left]
        show unitInterval.symm (y 0) = toI ((1 - ((0 : unitInterval) : ℝ)) * min (y 0 : ℝ) (1 - y 0))
        rw [min_eq_right hle, Set.Icc.coe_zero, sub_zero, one_mul]
        apply Subtype.ext
        rw [toI_val _ (by linarith) (by linarith)]
        rfl
      · simp only [Function.comp_apply, Equiv.swap_apply_right]
        show y 0 = toI (((0 : unitInterval) : ℝ) +
          (1 - ((0 : unitInterval) : ℝ)) * max (y 0 : ℝ) (1 - y 0))
        rw [max_eq_left hle, Set.Icc.coe_zero, sub_zero, one_mul, zero_add]
        exact Subtype.ext (toI_val _ hy0 hy1).symm
  obtain ⟨L, hL, hL0, hLH⟩ := hS 1 H h Hc hc compat
  have fib : ∀ z, ((z.1 0 : ℝ) = 0 ∨ (z.1 0 : ℝ) = 1 ∨ (z.2 : ℝ) = 1) →
      ff (L z) = 0 ∨ ff (L z) = 1 := by
    intro z hz
    apply fibre
    rw [hLH z]
    show Quotient.mk _ (HU z) = _
    rw [HU_01 z hz]
  let y0 : Fin 1 → unitInterval := fun _ => 0
  let y1 : Fin 1 → unitInterval := fun _ => 1
  have A := const01 (fun s => ff (L (y0, s)))
    (ff_cont.comp (hL.comp (continuous_const.prodMk continuous_id)))
    (fun s => fib _ (Or.inl rfl))
  have B := const01 (fun s => ff (L (y1, s)))
    (ff_cont.comp (hL.comp (continuous_const.prodMk continuous_id)))
    (fun s => fib _ (Or.inr (Or.inl rfl)))
  have C := const01 (fun t => ff (L ((fun _ => t), 1)))
    (ff_cont.comp (hL.comp ((continuous_pi fun _ => continuous_id).prodMk continuous_const)))
    (fun t => fib _ (Or.inr (Or.inr rfl)))
  have A' : ff (h y0) = ff (L (y0, 1)) := by rw [← hL0]; exact A
  have B' : ff (h y1) = ff (L (y1, 1)) := by rw [← hL0]; exact B
  have e0 : ff (h y0) = 0 := by
    show ff (Quotient.mk _ (hU y0)) = 0
    rw [ff_mk]
    simp [hU, gg, y0]
  have e1 : ff (h y1) = 1 := by
    show ff (Quotient.mk _ (hU y1)) = 1
    rw [ff_mk]
    simp [hU, gg, y1]
  have : ff (h y0) = ff (h y1) := by
    rw [A', B']
    exact C
  rw [e0, e1] at this
  norm_num at this
