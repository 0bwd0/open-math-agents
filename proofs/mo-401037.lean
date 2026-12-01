import OMAStatements.S_mo_401037
import Mathlib
open Set MeasureTheory OMA.S_mo_401037
private def I (x r : ℝ) := Ioo (x-r) (x+r^2)
private def sys : Balls ℝ volume where
  ball := I
  op := fun _ _ _ => isOpen_Ioo
  bounded := fun _ _ _ => Metric.isBounded_Ioo _ _
  mono := by
    intro x r s hr hs z hz
    obtain ⟨h,k⟩ := hz
    constructor <;> nlinarith [mul_pos (sub_pos.2 hs) (by linarith : 0 < s+r)]
  exhaust := by
    intro x
    apply eq_univ_of_forall
    intro z
    simp only [mem_iUnion]
    refine ⟨|z-x|+1, by positivity, ?_⟩
    constructor <;> nlinarith [le_abs_self (z-x), neg_le_abs (z-x), sq_nonneg |z-x|, abs_nonneg (z-x)]
  shrink := by
    intro x
    ext z
    simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro h
      by_contra hn
      rcases lt_or_gt_of_ne hn with hlt|hgt
      · exact (lt_irrefl z) (by simpa [I] using (h (x-z) (by linarith)).1)
      · have k := (h (Real.sqrt (z-x)) (Real.sqrt_pos.2 (by linarith))).2
        rw [Real.sq_sqrt (by linarith)] at k
        linarith
    · rintro rfl r hr
      constructor <;> nlinarith [sq_pos_of_pos hr]
  positive := by intro x r hr; rw [I, Real.volume_Ioo, ENNReal.ofReal_pos]; nlinarith [sq_nonneg r]
  finite := by simp [I, Real.volume_Ioo]
  star := by
    refine ⟨3, by norm_num, ?_⟩
    intro x r hr
    calc
      _ ≤ volume (Ioo (x-2*r-r^2) (x+2*r^2+r)) := by
        apply measure_mono
        intro z hz
        simp only [mem_iUnion] at hz
        obtain ⟨y, ⟨w,hw,hw'⟩, hz⟩ := hz
        obtain ⟨a,b⟩ := hw
        obtain ⟨c,d⟩ := hw'
        obtain ⟨e,g⟩ := hz
        constructor <;> linarith
      _ = _ := by rw [I, Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]; congr 1; ring

private def seg (a : ℝ) := Ioo (-2*a) (-a)
private noncomputable def test (a : ℝ) : ℝ → ℝ := (seg a).indicator (fun _ => 1)
private lemma av (a x r : ℝ) : avg volume (test a) (I x r) = ENNReal.ofReal (volume.real (I x r ∩ seg a) / volume.real (I x r)) := by
  have h : (fun z => |test a z|) = test a := by
    funext z
    by_cases hz : z ∈ seg a <;> simp [test, hz]
  unfold avg
  rw [h, test, setIntegral_indicator (show MeasurableSet (seg a) from measurableSet_Ioo)]
  simp
private lemma len (x r : ℝ) (hr : 0 < r) : volume.real (I x r) = r+r^2 := by
  rw [Measure.real, I, Real.volume_Ioo, ENNReal.toReal_ofReal (by nlinarith [sq_nonneg r])]; ring
private lemma sizeSeg (a : ℝ) (ha : 0 < a) : volume.real (seg a) = a := by
  rw [Measure.real, seg, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
private lemma upper (a r : ℝ) (ha : 1 < a) (hr : 0 < r) : avg volume (test a) (I 0 r) ≤ ENNReal.ofReal (1/a) := by
  rw [av, len _ _ hr]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : r ≤ a
  · have he : I 0 r ∩ seg a = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro z ⟨⟨hz,_⟩,⟨_,k⟩⟩
      linarith
    rw [he]; simp; positivity
  · have hm := ENNReal.toReal_mono (show volume (seg a) ≠ ⊤ by simp [seg, Real.volume_Ioo]) (measure_mono (inter_subset_right : I 0 r ∩ seg a ⊆ seg a))
    change volume.real _ ≤ volume.real _ at hm
    rw [sizeSeg a (by linarith)] at hm
    apply (div_le_div_iff₀ (by positivity) (by linarith : 0<a)).2
    nlinarith [mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ a), sq_nonneg (r-a), mul_nonneg (by linarith : 0 ≤ r-a) (by linarith : 0 ≤ a)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401037.main) := by
  intro H
  obtain ⟨C,hC,h⟩ := H ℝ volume sys
  let t := 6*C+2
  have ht : 1 < t := by dsimp [t]; linarith
  have ht' : 0 < t := by linarith
  let a := t^2
  have ha : 1 < a := by dsimp [a]; nlinarith [sq_nonneg (t-1)]
  have ha' : 0 < a := by linarith
  have hh := h (test a) ((integrableOn_const (C := (1:ℝ)) (s := seg a) (by simp [seg, Real.volume_Ioo])).integrable_indicator measurableSet_Ioo |>.locallyIntegrable) 0
  have mem : (0:ℝ) ∈ I (-2*a) (2*t) := by constructor <;> dsimp [a] <;> nlinarith
  have sub : seg a ⊆ I (-2*a) (2*t) := by intro z hz; obtain ⟨u,v⟩ := hz; constructor <;> dsimp [a] at * <;> nlinarith
  have low : avg volume (test a) (I (-2*a) (2*t)) ≤ (⨆ y : ℝ, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : (0:ℝ) ∈ I y r), avg volume (test a) (I y r)) := by
    apply le_iSup_of_le (-2*a)
    apply le_iSup_of_le (2*t)
    apply le_iSup_of_le (by linarith : 0<2*t)
    apply le_iSup_of_le mem
    rfl
  have ub : (⨆ r, ⨆ (_ : 0 < r), avg volume (test a) (I 0 r)) ≤ ENNReal.ofReal (1/a) := iSup_le fun r => iSup_le fun hr => upper a r ha hr
  have bad := low.trans (hh.trans (mul_le_mul_right ub (ENNReal.ofReal C)))
  rw [av, inter_eq_self_of_subset_right sub, sizeSeg _ ha', len _ _ (by linarith), ← ENNReal.ofReal_mul hC.le] at bad
  have b := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C*(1/a))).1 bad
  have q := (div_le_div_iff₀ (by positivity : 0<2*t+(2*t)^2) ha').1 (show a/(2*t+(2*t)^2) ≤ C/a by simpa [div_eq_mul_inv] using b)
  dsimp [a,t] at q
  nlinarith [sq_nonneg C, mul_nonneg (sq_nonneg C) hC.le, sq_nonneg (C^2)]
