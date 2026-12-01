import OMAStatements.S_mo_255436
import Mathlib
open OMA.S_mo_255436 MeasureTheory ProbabilityTheory
private lemma cb (x τ : ℝ) (ht : 0 ≤ τ) : |clip x τ| ≤ τ :=
  abs_le.mpr ⟨le_max_left .., max_le (by linarith) (min_le_right ..)⟩
private lemma point (x y τ t : ℝ) (hτ : 0 ≤ τ) (ht : 0 < t) :
    |clip x τ * clip y τ - x*y| * (t^2 * Real.exp (t*τ)) ≤
      2 * ((Real.exp (3*t*x) + Real.exp (-(3*t)*x)) + (Real.exp (3*t*y) + Real.exp (-(3*t)*y))) := by
  let m := max |x| |y|
  have hx : |x| ≤ m := le_max_left ..
  have hy : |y| ≤ m := le_max_right ..
  by_cases h : m ≤ τ
  · obtain ⟨xl,xu⟩ := abs_le.mp (hx.trans h)
    obtain ⟨yl,yu⟩ := abs_le.mp (hy.trans h)
    simp [clip, min_eq_left xu, min_eq_left yu, max_eq_right xl, max_eq_right yl]; positivity
  have hm := le_of_not_ge h
  have hm0 := hτ.trans hm
  have hc := mul_le_mul ((cb x τ hτ).trans hm) ((cb y τ hτ).trans hm) (abs_nonneg _) hm0
  have hp := mul_le_mul hx hy (abs_nonneg _) hm0
  have hd := abs_sub (clip x τ * clip y τ) (x*y)
  simp only [abs_mul] at hd
  have hh : |clip x τ * clip y τ - x*y| ≤ 2*(m*m) := by linarith
  have h1 : t*m ≤ Real.exp (t*m) := by linarith [Real.add_one_le_exp (t*m)]
  have h2 := mul_self_le_mul_self (mul_nonneg ht.le hm0) h1
  have aux (a : ℝ) : Real.exp (3*t*|a|) ≤ Real.exp (3*t*a) + Real.exp (-(3*t)*a) := by
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha]; linarith [Real.exp_pos (-(3*t)*a)]
    · rw [abs_of_nonpos ha, mul_neg, neg_mul]; linarith [Real.exp_pos (3*t*a)]
  calc
    _ ≤ (2*(m*m)) * (t^2 * Real.exp (t*τ)) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = 2 * (((t*m)*(t*m)) * Real.exp (t*τ)) := by ring
    _ ≤ 2 * ((Real.exp (t*m)*Real.exp (t*m)) * Real.exp (t*m)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h2 (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm ht.le))
          (by positivity) (by positivity)) (by positivity)
    _ = 2 * Real.exp (3*t*m) := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := by rcases max_choice |x| |y| with he|he <;> dsimp [m] <;> rw [he] <;> linarith [aux x, aux y, Real.exp_pos (3*t*x), Real.exp_pos (-(3*t)*x), Real.exp_pos (3*t*y), Real.exp_pos (-(3*t)*y)]

theorem OMA.solution : type_of% @OMA.S_mo_255436.main := by
  intro Ω m P hp X Y v w α τ t hX hY hα hτ ht
  have mx := hX.aemeasurable
  have my := hY.aemeasurable
  have mg {Z : Ω → ℝ} {u : NNReal} (h : HasLaw Z (gaussianReal 0 u) P) (s : ℝ) :
      Integrable (fun z => Real.exp (s*Z z)) P ∧ (∫ z, Real.exp (s*Z z) ∂P) = Real.exp (s^2*u/2) := by
    let f := fun a : ℝ => Real.exp (s*a)
    have hi : Integrable f (gaussianReal 0 u) := integrable_exp_mul_gaussianReal s
    constructor
    · apply (integrable_map_measure (g := f) (by dsimp [f]; fun_prop) h.aemeasurable).mp
      rwa [h.map_eq]
    · change (∫ z, (f ∘ Z) z ∂P) = _
      rw [h.integral_comp hi.aestronglyMeasurable]; simpa [mgf,f,mul_comm] using congrFun (mgf_id_gaussianReal (μ := 0) (v := u)) s
  let B (Z : Ω → ℝ) := fun z => Real.exp (3*t*Z z) + Real.exp (-(3*t)*Z z)
  have bint {Z : Ω → ℝ} {u : NNReal} (h : HasLaw Z (gaussianReal 0 u) P) : Integrable (B Z) P := (mg h _).1.add (mg h _).1
  have beq {Z : Ω → ℝ} {u : NNReal} (h : HasLaw Z (gaussianReal 0 u) P) : (∫ z, B Z z ∂P) = 2 * Real.exp ((3*t)^2*u/2) := by
    dsimp [B]; rw [integral_add (mg h _).1 (mg h _).1, (mg h _).2, (mg h _).2, neg_sq]; ring
  let D := t^2 * Real.exp (t*τ)
  have hD : 0 < D := by dsimp [D]; positivity
  let C := fun z => clip (X z) τ * clip (Y z) τ
  have hc : Integrable C P := by
    refine Integrable.of_bound ?_ (τ^2) ?_
    · have hclip : Continuous (fun x : ℝ => clip x τ) := by
        unfold clip
        fun_prop
      exact (hclip.aestronglyMeasurable.comp_aemeasurable mx).mul
        (hclip.aestronglyMeasurable.comp_aemeasurable my)
    · filter_upwards [] with z
      dsimp [C]; rw [abs_mul, pow_two]
      exact mul_le_mul (cb _ _ hτ) (cb _ _ hτ) (abs_nonneg _) hτ
  let F := fun z => C z - X z*Y z
  have bound : ∀ z, |F z| ≤ 2*(B X z+B Y z)/D := fun z => (le_div_iff₀ hD).mpr (point _ _ _ _ hτ ht)
  have hi := (((bint hX).add (bint hY)).const_mul 2).div_const D
  have hf : Integrable F P := by
    apply hi.mono' _ (Filter.Eventually.of_forall bound)
    dsimp [F,C,clip]; fun_prop
  have hp' : Integrable (fun z => X z*Y z) P := by convert hc.sub hf using 1; ext z; dsimp [F]; ring
  rw [← hα, ← integral_sub hc hp']
  calc
    _ ≤ ∫ z, |F z| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ z, 2*(B X z+B Y z)/D ∂P := integral_mono hf.abs hi bound
    _ = _ := by rw [integral_div, integral_const_mul, integral_add (bint hX) (bint hY), beq hX, beq hY]
