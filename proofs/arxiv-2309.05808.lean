import OMAStatements.S_arxiv_2309_05808
import Mathlib

open OMA.S_arxiv_2309_05808

private lemma projectiveAtCritical_eq_zero {s t A B C D : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : projectiveAtCritical s t A B C D) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m1 := h 1 (-1)
  have hB : B = 0 := by nlinarith
  have hC : C = 0 := by nlinarith
  have hA : A = 0 := by nlinarith
  have hD : D = 0 := by nlinarith
  exact ⟨hA, hB, hC, hD⟩

private lemma traceCorrection_bound {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |traceCorrection x y z (-y) x 0| ≤ 3000 * (|x * y| + |y * z| + |z * x|) := by
  have hx2 : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
  have hy2 : |y| ^ 2 ≤ 1 := by nlinarith [abs_nonneg y]
  have hz2 : |z| ^ 2 ≤ 1 := by nlinarith [abs_nonneg z]
  have hx3 : |x| ^ 3 ≤ 1 := by nlinarith [abs_nonneg x]
  have hy3 : |y| ^ 3 ≤ 1 := by nlinarith [abs_nonneg y]
  have hz3 : |z| ^ 3 ≤ 1 := by nlinarith [abs_nonneg z]
  have hx4 : |x| ^ 4 ≤ 1 := by nlinarith [abs_nonneg x]
  have hy4 : |y| ^ 4 ≤ 1 := by nlinarith [abs_nonneg y]
  have hz4 : |z| ^ 4 ≤ 1 := by nlinarith [abs_nonneg z]
  have hpoly : ∀ a : ℝ, |a| ≤ 1 → |24 - 216 * a ^ 2| ≤ 240 := fun a ha => by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
    have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
    rw [abs_le]; constructor <;> linarith
  have hpoly2 : ∀ a : ℝ, |a| ≤ 1 → |12 * a ^ 2 - 54 * a ^ 4| ≤ 66 := fun a ha => by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
    have ha4 : a ^ 4 ≤ 1 := by nlinarith [sq_nonneg a]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]
  have hpoly3 : ∀ a : ℝ, |a| ≤ 1 → |12 * a - 54 * a ^ 3| ≤ 66 := fun a ha => by
    have ha3 : |a ^ 3| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg a]
    have := abs_le.mp ha
    have := abs_le.mp ha3
    rw [abs_le]; constructor <;> linarith
  have hcub : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ 1 → |a ^ 3 - 3 * a * b ^ 2| ≤ 4 := fun a b ha hb => by
    have ha3 : |a ^ 3| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg a]
    have hab : |a * b ^ 2| ≤ 1 := by
      rw [abs_mul, abs_pow]
      have hb2 : |b| ^ 2 ≤ 1 := by nlinarith [abs_nonneg b]
      nlinarith [abs_nonneg a, sq_nonneg |b|]
    have := abs_le.mp ha3
    have := abs_le.mp hab
    rw [abs_le]; constructor <;> linarith
  have ht1 : |traceTerm x y z (-y) x 0| ≤ 1158 * |x * y| + 198 * |z * x| := by
    have hsplit : traceTerm x y z (-y) x 0 =
        -(x * y) * ((24 - 216 * x ^ 2) * (y ^ 3 - 3 * y * z ^ 2)) +
        (12 * x ^ 2 - 54 * x ^ 4) * (3 * y * (x * y) - 3 * z * (z * x)) := by
      unfold traceTerm harmonicCubic cubicD; ring
    rw [hsplit]
    have ha : |-(x * y) * ((24 - 216 * x ^ 2) * (y ^ 3 - 3 * y * z ^ 2))| ≤ 960 * |x * y| := by
      rw [abs_mul, abs_neg, abs_mul]
      have h1 := hpoly x hx
      have h2 := hcub y z hy hz
      nlinarith [abs_nonneg (x * y), abs_nonneg (24 - 216 * x ^ 2), abs_nonneg (y ^ 3 - 3 * y * z ^ 2)]
    have hb : |(12 * x ^ 2 - 54 * x ^ 4) * (3 * y * (x * y) - 3 * z * (z * x))| ≤
        198 * |x * y| + 198 * |z * x| := by
      rw [abs_mul]
      have h1 := hpoly2 x hx
      have h2 : |3 * y * (x * y) - 3 * z * (z * x)| ≤ 3 * |x * y| + 3 * |z * x| := by
        have htri := abs_sub (3 * y * (x * y)) (3 * z * (z * x))
        rw [abs_mul, abs_mul, abs_mul, abs_mul] at htri
        norm_num at htri
        nlinarith [abs_nonneg (x * y), abs_nonneg (z * x)]
      nlinarith [abs_nonneg (12 * x ^ 2 - 54 * x ^ 4), abs_nonneg (3 * y * (x * y) - 3 * z * (z * x))]
    linarith [abs_add_le (-(x * y) * ((24 - 216 * x ^ 2) * (y ^ 3 - 3 * y * z ^ 2)))
      ((12 * x ^ 2 - 54 * x ^ 4) * (3 * y * (x * y) - 3 * z * (z * x)))]
  have ht2 : |traceTerm y z x x 0 (-y)| ≤ 1356 * |x * y| := by
    have hsplit : traceTerm y z x x 0 (-y) =
        (x * y) * ((24 - 216 * y ^ 2) * (z ^ 3 - 3 * z * x ^ 2)) +
        (x * y) * ((12 * y ^ 2 - 54 * y ^ 4) * (6 * z)) := by
      unfold traceTerm harmonicCubic cubicD; ring
    rw [hsplit]
    have ha : |(x * y) * ((24 - 216 * y ^ 2) * (z ^ 3 - 3 * z * x ^ 2))| ≤ 960 * |x * y| := by
      rw [abs_mul, abs_mul]
      have h1 := hpoly y hy
      have h2 := hcub z x hz hx
      nlinarith [abs_nonneg (x * y), abs_nonneg (24 - 216 * y ^ 2), abs_nonneg (z ^ 3 - 3 * z * x ^ 2)]
    have hb : |(x * y) * ((12 * y ^ 2 - 54 * y ^ 4) * (6 * z))| ≤ 396 * |x * y| := by
      rw [abs_mul, abs_mul, abs_mul]
      norm_num
      have h1 := hpoly2 y hy
      nlinarith [abs_nonneg (x * y), abs_nonneg (12 * y ^ 2 - 54 * y ^ 4), abs_nonneg z]
    linarith [abs_add_le ((x * y) * ((24 - 216 * y ^ 2) * (z ^ 3 - 3 * z * x ^ 2)))
      ((x * y) * ((12 * y ^ 2 - 54 * y ^ 4) * (6 * z)))]
  have ht3 : |traceTerm z x y 0 (-y) x| ≤ 198 * |y * z| + 594 * |z * x| := by
    have hsplit : traceTerm z x y 0 (-y) x =
        (12 * z - 54 * z ^ 3) * (3 * y ^ 2 * (y * z) - 9 * x * y * (z * x)) := by
      unfold traceTerm harmonicCubic cubicD; ring
    rw [hsplit, abs_mul]
    have h1 := hpoly3 z hz
    have h2 : |3 * y ^ 2 * (y * z) - 9 * x * y * (z * x)| ≤ 3 * |y * z| + 9 * |z * x| := by
      have htri := abs_sub (3 * y ^ 2 * (y * z)) (9 * x * y * (z * x))
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_pow] at htri
      norm_num at htri
      have hxy : |x| * |y| ≤ 1 := by nlinarith [abs_nonneg x, abs_nonneg y]
      nlinarith [abs_nonneg (y * z), abs_nonneg (z * x)]
    nlinarith [abs_nonneg (12 * z - 54 * z ^ 3), abs_nonneg (3 * y ^ 2 * (y * z) - 9 * x * y * (z * x))]
  unfold traceCorrection
  have htri1 := abs_add_le (traceTerm x y z (-y) x 0 + traceTerm y z x x 0 (-y))
    (traceTerm z x y 0 (-y) x)
  have htri2 := abs_add_le (traceTerm x y z (-y) x 0) (traceTerm y z x x 0 (-y))
  linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)]

private lemma traceCorrection_cyclic (x y z u v w : ℝ) :
    traceCorrection x y z u v w = traceCorrection y z x v w u := by
  unfold traceCorrection; ring

private lemma not_vanishingAt (p : UnitSphere) : ¬ vanishingAt p := by
  intro hvan
  set x := p.val 0
  set y := p.val 1
  set z := p.val 2
  have hnorm : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have hp : ‖p.val‖ = 1 := by simpa [UnitSphere] using p.2
    have hsq : ‖p.val‖ ^ 2 = 1 := by rw [hp]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
    exact hsq
  have hx : |x| ≤ 1 := by
    have : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y, sq_nonneg z]
    nlinarith [sq_abs x]
  have hy : |y| ≤ 1 := by
    have : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg z]
    nlinarith [sq_abs y]
  have hz : |z| ≤ 1 := by
    have : z ^ 2 ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg y]
    nlinarith [sq_abs z]
  have hxy0 : traceDerivative 1 2 3 x y z (-y) x 0 = 0 :=
    (hvan (-y) x 0 (by ring)).1
  have hyz0 : traceDerivative 1 2 3 x y z 0 (-z) y = 0 :=
    (hvan 0 (-z) y (by ring)).1
  have hzx0 : traceDerivative 1 2 3 x y z z 0 (-x) = 0 :=
    (hvan z 0 (-x) (by ring)).1
  have h1 : 8 * |x * y| ≤ 3 / 10 * (|x * y| + |y * z| + |z * x|) := by
    unfold traceDerivative perturbationSize at hxy0
    have heq : 8 * (x * y) = (1 / 10000 : ℝ) * traceCorrection x y z (-y) x 0 := by linarith
    have habs : |8 * (x * y)| = |(1 / 10000 : ℝ) * traceCorrection x y z (-y) x 0| :=
      congrArg abs heq
    rw [abs_mul, abs_mul] at habs
    norm_num at habs
    linarith [traceCorrection_bound hx hy hz]
  have h2 : 8 * |y * z| ≤ 3 / 10 * (|x * y| + |y * z| + |z * x|) := by
    unfold traceDerivative perturbationSize at hyz0
    have heq : 8 * (y * z) = (1 / 10000 : ℝ) * traceCorrection x y z 0 (-z) y := by linarith
    rw [traceCorrection_cyclic] at heq
    have habs : |8 * (y * z)| = |(1 / 10000 : ℝ) * traceCorrection y z x (-z) y 0| :=
      congrArg abs heq
    rw [abs_mul, abs_mul] at habs
    norm_num at habs
    have hbd := traceCorrection_bound hy hz hx
    have heq_s : |y * z| + |z * x| + |x * y| = |x * y| + |y * z| + |z * x| := by ring
    linarith
  have h3 : 16 * |z * x| ≤ 3 / 10 * (|x * y| + |y * z| + |z * x|) := by
    unfold traceDerivative perturbationSize at hzx0
    have heq : -(16 * (z * x)) = (1 / 10000 : ℝ) * traceCorrection x y z z 0 (-x) := by linarith
    rw [traceCorrection_cyclic, traceCorrection_cyclic] at heq
    have habs : |-(16 * (z * x))| = |(1 / 10000 : ℝ) * traceCorrection z x y (-x) z 0| :=
      congrArg abs heq
    rw [abs_neg, abs_mul, abs_mul] at habs
    norm_num at habs
    have hbd := traceCorrection_bound hz hx hy
    have heq_s : |z * x| + |x * y| + |y * z| = |x * y| + |y * z| + |z * x| := by ring
    linarith
  have hsum_zero : |x * y| + |y * z| + |z * x| = 0 := by
    linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)]
  have hxy : x * y = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)])
  have hyz : y * z = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)])
  have hzx : z * x = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x * y), abs_nonneg (y * z), abs_nonneg (z * x)])
  rcases eq_or_ne x 0 with hx0 | hx0
  · rcases eq_or_ne y 0 with hy0 | hy0
    · have hz2 : z ^ 2 = 1 := by rw [hx0, hy0] at hnorm; linarith
      have hc := (hvan 1 0 0 (by rw [hx0, hy0]; ring)).2 (by norm_num)
      unfold cubicDerivative perturbationSize radiusTerm harmonicCubic cubicD cubicDD at hc
      rw [hx0, hy0] at hc
      have hz4 : z ^ 4 = 1 := by nlinarith
      nlinarith
    · have hz0 : z = 0 := (mul_eq_zero.mp hyz).resolve_left hy0
      have hy2 : y ^ 2 = 1 := by rw [hx0, hz0] at hnorm; linarith
      have hc := (hvan 0 0 1 (by rw [hx0, hz0]; ring)).2 (by norm_num)
      unfold cubicDerivative perturbationSize radiusTerm harmonicCubic cubicD cubicDD at hc
      rw [hx0, hz0] at hc
      have hy4 : y ^ 4 = 1 := by nlinarith
      nlinarith
  · have hy0 : y = 0 := (mul_eq_zero.mp hxy).resolve_left hx0
    have hz0 : z = 0 := (mul_eq_zero.mp hzx).resolve_right hx0
    have hx2 : x ^ 2 = 1 := by rw [hy0, hz0] at hnorm; linarith
    have hc := (hvan 0 1 0 (by rw [hy0, hz0]; ring)).2 (by norm_num)
    unfold cubicDerivative perturbationSize radiusTerm harmonicCubic cubicD cubicDD at hc
    rw [hy0, hz0] at hc
    have hx4 : x ^ 4 = 1 := by nlinarith
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05808.main) := by
  rintro ⟨r, hr_cont, hmax⟩
  have hne : (Set.univ : Set UnitSphere).Nonempty := by
    refine ⟨⟨!₂[1, 0, 0], ?_⟩, Set.mem_univ _⟩
    simp [UnitSphere, EuclideanSpace.norm_eq]
  have hcomp : IsCompact (Set.univ : Set UnitSphere) := isCompact_univ
  obtain ⟨p, -, hp_max⟩ := hcomp.exists_isMaxOn hne hr_cont.continuousOn
  obtain ⟨s, t, A, B, C, D, hs, ht, hproj, himp⟩ := hmax p hp_max
  exact not_vanishingAt p (himp (projectiveAtCritical_eq_zero hs ht hproj))
