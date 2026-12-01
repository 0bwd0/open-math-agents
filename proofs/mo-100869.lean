import OMAStatements.S_mo_100869

/- 来源模块：ModuleObstruction。 -/
section

/-!
本文件只验证原题反例所需的代数关键引理，不代表原题已经解决。
基础环把仿射直线的 0、1 两点粘合；扭曲模要求这两点的值相差两倍。
所有论证都产生内核可检查的证明，不使用原题的未证明声明。
-/

open Polynomial

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/-- 粘合 0 和 1 两点的节点仿射曲线坐标代数。 -/
def nodalA : Subalgebra K K[X] where
  carrier := {f | eval 0 f = eval 1 f}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change eval 0 (f + g) = eval 1 (f + g)
    simp only [eval_add]
    rw [hf, hg]
  mul_mem' := by
    intro f g hf hg
    change eval 0 (f * g) = eval 1 (f * g)
    simp only [eval_mul]
    rw [hf, hg]
  algebraMap_mem' := by
    intro c
    simp

/-- 扭曲粘合的模：在 1 的值是在 0 的值的两倍。 -/
def twistedL : Submodule (nodalA K) K[X] where
  carrier := {f | eval 1 f = 2 * eval 0 f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change eval 1 (f + g) = 2 * eval 0 (f + g)
    simp only [eval_add]
    rw [hf, hg]
    ring
  smul_mem' := by
    intro a f hf
    change eval 1 ((a : K[X]) * f) = 2 * eval 0 ((a : K[X]) * f)
    simp only [eval_mul]
    have ha : eval 0 (a : K[X]) = eval 1 (a : K[X]) := a.property
    rw [← ha, hf]
    ring

/-- 第一个显式模元素。 -/
def firstSection : K[X] := X + 1

/-- 第二个显式模元素，在两个被粘合的点都为零。 -/
def secondSection : K[X] := X * (X - 1)

theorem firstSection_mem : firstSection K ∈ twistedL K := by
  change eval 1 (firstSection K) = 2 * eval 0 (firstSection K)
  norm_num [firstSection]

theorem secondSection_mem : secondSection K ∈ twistedL K := by
  change eval 1 (secondSection K) = 2 * eval 0 (secondSection K)
  norm_num [secondSection]

/-- 若该扭曲模由一个多项式生成，该多项式会同时整除两个互素截面。 -/
theorem twistedL_not_cyclic [CharZero K] :
    ¬ ∃ g : K[X], g ∈ twistedL K ∧
      ∀ f : K[X], f ∈ twistedL K →
        ∃ a : nodalA K, (a : K[X]) * g = f := by
  rintro ⟨g, hg, hgen⟩
  obtain ⟨a, ha⟩ := hgen (firstSection K) (firstSection_mem K)
  obtain ⟨b, hb⟩ := hgen (secondSection K) (secondSection_mem K)
  have hg_two : g ∣ (2 : K[X]) := by
    refine ⟨(a : K[X]) * (2 - X) + (b : K[X]), ?_⟩
    calc
      (2 : K[X]) = firstSection K * (2 - X) + secondSection K := by
        dsimp [firstSection, secondSection]
        ring
      _ = g * ((a : K[X]) * (2 - X) + (b : K[X])) := by
        rw [← ha, ← hb]
        ring
  have htwo_unit : IsUnit (2 : K[X]) := by
    change IsUnit (C (2 : K))
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num))
  have hg_unit : IsUnit g := isUnit_of_dvd_unit hg_two htwo_unit
  obtain ⟨c, hc, hcg⟩ := Polynomial.isUnit_iff.mp hg_unit
  have htw : c = 2 * c := by
    change eval 1 g = 2 * eval 0 g at hg
    simpa only [← hcg, eval_C] using hg
  have hc_zero : c = 0 := by
    have hcancel : c + c = c + 0 := by
      simpa only [two_mul, add_zero] using htw.symm
    exact add_left_cancel hcancel
  exact hc.ne_zero hc_zero

end

end MO100869
end

/- 来源模块：DualFrame。 -/
section

/-!
构造两个互为对偶的扭曲模，给出显式双基恒等式和二生成分解。
这些引理是原题反例的代数部分，不代替后续的平坦性和射影纤维验证。
-/

open Polynomial

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/-- 第一条对偶截面。 -/
def dualFirst : K[X] := C (1 / 6 : K) * (X ^ 2 - 4 * X + 6)

/-- 第二条对偶截面。 -/
def dualSecond : K[X] := C (1 / 6 : K) * (2 - X)

/-- 反向扭曲条件，避免在定义中对 2 作除法。 -/
def dualM : Submodule (nodalA K) K[X] where
  carrier := {f | 2 * eval 1 f = eval 0 f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change 2 * eval 1 (f + g) = eval 0 (f + g)
    simp only [eval_add]
    rw [mul_add, hf, hg]
  smul_mem' := by
    intro a f hf
    change 2 * eval 1 ((a : K[X]) * f) = eval 0 ((a : K[X]) * f)
    simp only [eval_mul]
    have ha : eval 0 (a : K[X]) = eval 1 (a : K[X]) := a.property
    rw [← ha]
    calc
      2 * (eval 0 (a : K[X]) * eval 1 f) =
          eval 0 (a : K[X]) * (2 * eval 1 f) := by ring
      _ = eval 0 (a : K[X]) * eval 0 f := by rw [hf]

/-- 双框架的核心恒等式，之后用于构造局部自由化和全局分裂。 -/
theorem dual_frame_identity [CharZero K] :
    firstSection K * dualFirst K + secondSection K * dualSecond K = 1 := by
  calc
    firstSection K * dualFirst K + secondSection K * dualSecond K =
        C (1 / 6 : K) * 6 := by
      dsimp [firstSection, secondSection, dualFirst, dualSecond]
      ring
    _ = C ((1 / 6 : K) * 6) := by rw [map_mul]; rfl
    _ = 1 := by norm_num

theorem dualFirst_mem [CharZero K] : dualFirst K ∈ dualM K := by
  change 2 * eval 1 (dualFirst K) = eval 0 (dualFirst K)
  norm_num [dualFirst]

theorem dualSecond_mem [CharZero K] : dualSecond K ∈ dualM K := by
  change 2 * eval 1 (dualSecond K) = eval 0 (dualSecond K)
  norm_num [dualSecond]

/-- 两种扭曲条件相抵消，乘积才是基础代数中的合法系数。 -/
theorem pairing_mem_nodal {f g : K[X]}
    (hf : f ∈ twistedL K) (hg : g ∈ dualM K) : g * f ∈ nodalA K := by
  change eval 1 f = 2 * eval 0 f at hf
  change 2 * eval 1 g = eval 0 g at hg
  change eval 0 (g * f) = eval 1 (g * f)
  simp only [eval_mul]
  rw [hf, ← hg]
  ring

/-- 正向扭曲模由两条显式截面生成，系数确实属于 A 而非仅属于 K[t]。 -/
theorem twistedL_generated_by_two [CharZero K] {f : K[X]} (hf : f ∈ twistedL K) :
    ∃ a b : nodalA K,
      f = (a : K[X]) * firstSection K + (b : K[X]) * secondSection K := by
  let a : nodalA K := ⟨dualFirst K * f, pairing_mem_nodal K hf (dualFirst_mem K)⟩
  let b : nodalA K := ⟨dualSecond K * f, pairing_mem_nodal K hf (dualSecond_mem K)⟩
  refine ⟨a, b, ?_⟩
  change f = (dualFirst K * f) * firstSection K + (dualSecond K * f) * secondSection K
  calc
    f = f * 1 := by ring
    _ = f * (firstSection K * dualFirst K + secondSection K * dualSecond K) := by
      rw [dual_frame_identity]
    _ = (dualFirst K * f) * firstSection K +
        (dualSecond K * f) * secondSection K := by ring

/-- 对偶扭曲模同样二生成，是线性方程模的直接候选。 -/
theorem dualM_generated_by_two [CharZero K] {g : K[X]} (hg : g ∈ dualM K) :
    ∃ a b : nodalA K,
      g = (a : K[X]) * dualFirst K + (b : K[X]) * dualSecond K := by
  let a : nodalA K := ⟨g * firstSection K, pairing_mem_nodal K (firstSection_mem K) hg⟩
  let b : nodalA K := ⟨g * secondSection K, pairing_mem_nodal K (secondSection_mem K) hg⟩
  refine ⟨a, b, ?_⟩
  change g = (g * firstSection K) * dualFirst K + (g * secondSection K) * dualSecond K
  calc
    g = g * 1 := by ring
    _ = g * (firstSection K * dualFirst K + secondSection K * dualSecond K) := by
      rw [dual_frame_identity]
    _ = (g * firstSection K) * dualFirst K +
        (g * secondSection K) * dualSecond K := by ring

/-- 对偶模也不能由单个元素生成，故后续方程模不能是全局主模。 -/
theorem dualM_not_cyclic [CharZero K] :
    ¬ ∃ g : K[X], g ∈ dualM K ∧
      ∀ f : K[X], f ∈ dualM K →
        ∃ a : nodalA K, (a : K[X]) * g = f := by
  rintro ⟨g, hg, hgen⟩
  obtain ⟨a, ha⟩ := hgen (dualFirst K) (dualFirst_mem K)
  obtain ⟨b, hb⟩ := hgen (dualSecond K) (dualSecond_mem K)
  have hg_one : g ∣ (1 : K[X]) := by
    refine ⟨firstSection K * (a : K[X]) + secondSection K * (b : K[X]), ?_⟩
    calc
      (1 : K[X]) = firstSection K * dualFirst K +
          secondSection K * dualSecond K := (dual_frame_identity K).symm
      _ = g * (firstSection K * (a : K[X]) + secondSection K * (b : K[X])) := by
        rw [← ha, ← hb]
        ring
  have hg_unit : IsUnit g := isUnit_iff_dvd_one.mpr hg_one
  obtain ⟨c, hc, hcg⟩ := Polynomial.isUnit_iff.mp hg_unit
  have htw : 2 * c = c := by
    change 2 * eval 1 g = eval 0 g at hg
    simpa only [← hcg, eval_C] using hg
  have hc_zero : c = 0 := by
    have hcancel : c + c = c + 0 := by
      simpa only [two_mul, add_zero] using htw
    exact add_left_cancel hcancel
  exact hc.ne_zero hc_zero

end

end MO100869
end

/- 来源模块：EquationModule。 -/
section

/-!
把对偶扭曲模嵌入两个合法的 A 系数，得到一次方程的系数模。
本文件只处理一次齐次部分，不声称已经证明整个齐次理想的饱和或射影平坦性。
-/

open Polynomial

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/-- 对偶截面乘以两个原截面；每个乘积都满足基础代数的粘合条件。 -/
def equationMap : dualM K →ₗ[nodalA K] (nodalA K × nodalA K) where
  toFun g :=
    (⟨(g : K[X]) * firstSection K, pairing_mem_nodal K (firstSection_mem K) g.property⟩,
     ⟨(g : K[X]) * secondSection K, pairing_mem_nodal K (secondSection_mem K) g.property⟩)
  map_add' f g := by
    apply Prod.ext
    · apply Subtype.ext
      change ((f : K[X]) + (g : K[X])) * firstSection K =
        (f : K[X]) * firstSection K + (g : K[X]) * firstSection K
      ring
    · apply Subtype.ext
      change ((f : K[X]) + (g : K[X])) * secondSection K =
        (f : K[X]) * secondSection K + (g : K[X]) * secondSection K
      ring
  map_smul' a g := by
    apply Prod.ext
    · apply Subtype.ext
      change ((a : K[X]) * (g : K[X])) * firstSection K =
        (a : K[X]) * ((g : K[X]) * firstSection K)
      ring
    · apply Subtype.ext
      change ((a : K[X]) * (g : K[X])) * secondSection K =
        (a : K[X]) * ((g : K[X]) * secondSection K)
      ring

/-- 两条系数同时为零时，双基恒等式恢复原截面，故嵌入没有核。 -/
theorem equationMap_injective [CharZero K] : Function.Injective (equationMap K) := by
  intro f g hfg
  have hu : (f : K[X]) * firstSection K = (g : K[X]) * firstSection K :=
    congrArg (fun p : nodalA K × nodalA K => ((p.1 : nodalA K) : K[X])) hfg
  have hv : (f : K[X]) * secondSection K = (g : K[X]) * secondSection K :=
    congrArg (fun p : nodalA K × nodalA K => ((p.2 : nodalA K) : K[X])) hfg
  apply Subtype.ext
  calc
    (f : K[X]) = (f : K[X]) *
        (firstSection K * dualFirst K + secondSection K * dualSecond K) := by
      rw [dual_frame_identity]; ring
    _ = ((f : K[X]) * firstSection K) * dualFirst K +
        ((f : K[X]) * secondSection K) * dualSecond K := by ring
    _ = ((g : K[X]) * firstSection K) * dualFirst K +
        ((g : K[X]) * secondSection K) * dualSecond K := by rw [hu, hv]
    _ = (g : K[X]) *
        (firstSection K * dualFirst K + secondSection K * dualSecond K) := by ring
    _ = (g : K[X]) := by rw [dual_frame_identity]; ring

/-- 候选齐次理想的一次部分，以两坐标系数模表示。 -/
def lineEquationModule : Submodule (nodalA K) (nodalA K × nodalA K) :=
  LinearMap.range (equationMap K)

/-- 一次方程的系数模不能由单个系数向量生成。 -/
theorem lineEquationModule_not_cyclic [CharZero K] :
    ¬ ∃ p : nodalA K × nodalA K, p ∈ lineEquationModule K ∧
      ∀ q : nodalA K × nodalA K, q ∈ lineEquationModule K →
        ∃ a : nodalA K, a • p = q := by
  rintro ⟨p, hp, hgen⟩
  obtain ⟨g, rfl⟩ := hp
  apply dualM_not_cyclic K
  refine ⟨(g : K[X]), g.property, ?_⟩
  intro f hf
  let fm : dualM K := ⟨f, hf⟩
  obtain ⟨a, ha⟩ := hgen ((equationMap K) fm) ⟨fm, rfl⟩
  have heq : (equationMap K) (a • g) = (equationMap K) fm := by
    rw [map_smul]
    exact ha
  have hscalar := equationMap_injective K heq
  exact ⟨a, congrArg (fun m : dualM K => (m : K[X])) hscalar⟩

end

end MO100869
end

/- 来源模块：HomogeneousIdeal。 -/
section

/-!
在真正的三元多项式环中定义两条一次方程。双基给出迹为一、行列式为零
的系数矩阵；其补矩阵诱导多项式代数的回缩，随后验证商代数的平坦性。
-/

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/-- 第一条方程的第一系数，明确取值于 A。 -/
def coeff11 [CharZero K] : nodalA K :=
  ⟨dualFirst K * firstSection K, pairing_mem_nodal K (firstSection_mem K) (dualFirst_mem K)⟩

/-- 第一条方程的第二系数。 -/
def coeff12 [CharZero K] : nodalA K :=
  ⟨dualFirst K * secondSection K, pairing_mem_nodal K (secondSection_mem K) (dualFirst_mem K)⟩

/-- 第二条方程的第一系数。 -/
def coeff21 [CharZero K] : nodalA K :=
  ⟨dualSecond K * firstSection K, pairing_mem_nodal K (firstSection_mem K) (dualSecond_mem K)⟩

/-- 第二条方程的第二系数。 -/
def coeff22 [CharZero K] : nodalA K :=
  ⟨dualSecond K * secondSection K, pairing_mem_nodal K (secondSection_mem K) (dualSecond_mem K)⟩

variable [CharZero K]

/-- 对角系数给出基础的两个主开集覆盖所需的单位分解。 -/
theorem coefficient_trace : coeff11 K + coeff22 K = 1 := by
  apply Subtype.ext
  change dualFirst K * firstSection K + dualSecond K * secondSection K = 1
  simpa only [mul_comm] using dual_frame_identity K

/-- 两条方程的系数矩阵的行列式为零。 -/
theorem coefficient_determinant : coeff11 K * coeff22 K = coeff12 K * coeff21 K := by
  apply Subtype.ext
  change (dualFirst K * firstSection K) * (dualSecond K * secondSection K) =
    (dualFirst K * secondSection K) * (dualSecond K * firstSection K)
  ring

/-- 原题的三元标准分次多项式环；第三坐标在方程中保持自由。 -/
abbrev planeRing := MvPolynomial (Fin 3) (nodalA K)

open MvPolynomial

/-- 第一条一次齐次方程。 -/
def firstEquation : planeRing K := C (coeff11 K) * X 0 + C (coeff12 K) * X 1

/-- 第二条一次齐次方程。 -/
def secondEquation : planeRing K := C (coeff21 K) * X 0 + C (coeff22 K) * X 1

/-- 两条显式一次式生成的实际理想。 -/
def lineIdeal : Ideal (planeRing K) := Ideal.span {firstEquation K, secondEquation K}

/-- 补矩阵对应的坐标代换，第三坐标不变。 -/
def projectedVariable (i : Fin 3) : planeRing K :=
  if i = 0 then C (coeff22 K) * X 0 - C (coeff12 K) * X 1
  else if i = 1 then - C (coeff21 K) * X 0 + C (coeff11 K) * X 1
  else X i

/-- 坐标代换的代数同态。 -/
def lineProjection : planeRing K →ₐ[nodalA K] planeRing K := aeval (projectedVariable K)

/-- 投影将第一条方程消去。 -/
theorem lineProjection_first : lineProjection K (firstEquation K) = 0 := by
  have hdet : (C (coeff11 K) : planeRing K) * C (coeff22 K) =
      C (coeff12 K) * C (coeff21 K) := by
    rw [← map_mul, ← map_mul, coefficient_determinant]
  simp only [lineProjection, firstEquation, map_add, map_mul, aeval_C,
    algebraMap_eq, aeval_X, projectedVariable,
    show (1 : Fin 3) ≠ 0 from by decide, ↓reduceIte]
  calc
    (C (coeff11 K) * (C (coeff22 K) * X (0 : Fin 3) - C (coeff12 K) * X 1) +
        C (coeff12 K) * (- C (coeff21 K) * X 0 + C (coeff11 K) * X 1)) =
        (C (coeff11 K) * C (coeff22 K) - C (coeff12 K) * C (coeff21 K)) * X 0 := by ring
    _ = 0 := by rw [hdet, sub_self, zero_mul]

/-- 投影也将第二条方程消去。 -/
theorem lineProjection_second : lineProjection K (secondEquation K) = 0 := by
  have hdet : (C (coeff11 K) : planeRing K) * C (coeff22 K) =
      C (coeff12 K) * C (coeff21 K) := by
    rw [← map_mul, ← map_mul, coefficient_determinant]
  simp only [lineProjection, secondEquation, map_add, map_mul, aeval_C,
    algebraMap_eq, aeval_X, projectedVariable,
    show (1 : Fin 3) ≠ 0 from by decide, ↓reduceIte]
  calc
    (C (coeff21 K) * (C (coeff22 K) * X (0 : Fin 3) - C (coeff12 K) * X 1) +
        C (coeff22 K) * (- C (coeff21 K) * X 0 + C (coeff11 K) * X 1)) =
        (C (coeff11 K) * C (coeff22 K) - C (coeff12 K) * C (coeff21 K)) * X 1 := by ring
    _ = 0 := by rw [hdet, sub_self, zero_mul]

end

end MO100869
end

/- 来源模块：ProjectionKernel。 -/
section

/-!
验证坐标投影的核恰好是两条一次方程生成的理想。
这些核心引理供饱和性和三个标准仿射图的平坦性证明共同使用。
-/

namespace MO100869

noncomputable section

variable (K : Type*) [Field K] [CharZero K]

open MvPolynomial

/-- 显式指定基础环，避免嵌套多项式环的半环投影阻碍商类型推断。 -/
instance planeRingHasQuotient : HasQuotient (planeRing K) (Ideal (planeRing K)) :=
  @Ideal.instHasQuotient (planeRing K) (inferInstance : Ring (planeRing K))

/-- 投影消去两个理想生成元，因此消去整个理想。 -/
theorem lineIdeal_le_kernel : lineIdeal K ≤ RingHom.ker (lineProjection K) := by
  apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact lineProjection_first K
  · exact lineProjection_second K

/-- 第一坐标与其投影之差正好为第一条原始方程。 -/
theorem first_projection_defect : X (0 : Fin 3) - lineProjection K (X 0) = firstEquation K := by
  have ht : (C (coeff11 K) : planeRing K) + C (coeff22 K) = 1 := by
    rw [← map_add, coefficient_trace, map_one]
  have hh : (C (coeff22 K) : planeRing K) = 1 - C (coeff11 K) := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using ht
  simp only [lineProjection, aeval_X, projectedVariable, ↓reduceIte, firstEquation]
  rw [hh]
  ring

/-- 第二坐标的投影之差为第二条方程。 -/
theorem second_projection_defect : X (1 : Fin 3) - lineProjection K (X 1) = secondEquation K := by
  have ht : (C (coeff11 K) : planeRing K) + C (coeff22 K) = 1 := by
    rw [← map_add, coefficient_trace, map_one]
  have he : (C (coeff11 K) : planeRing K) = 1 - C (coeff22 K) :=
    eq_sub_iff_add_eq.mpr ht
  simp only [lineProjection, aeval_X, projectedVariable,
    show (1 : Fin 3) ≠ 0 from by decide, ↓reduceIte, secondEquation]
  rw [he]
  ring

/-- 每个坐标的投影改变量都在两条线性方程的理想中。 -/
theorem variable_projection_defect_mem (i : Fin 3) :
    X i - lineProjection K (X i) ∈ lineIdeal K := by
  fin_cases i
  · change X (0 : Fin 3) - lineProjection K (X 0) ∈ lineIdeal K
    rw [first_projection_defect K]
    exact Ideal.subset_span (by simp)
  · change X (1 : Fin 3) - lineProjection K (X 1) ∈ lineIdeal K
    rw [second_projection_defect K]
    exact Ideal.subset_span (by simp)
  · simp [lineProjection, projectedVariable]

/-- 多项式归纳把坐标改变量推广到任意多项式，不以未证明的商环性质作假设。 -/
theorem polynomial_projection_defect_mem (p : planeRing K) :
    p - lineProjection K p ∈ lineIdeal K := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lineProjection]
  | add p q hp hq =>
      have hsum := (lineIdeal K).add_mem hp hq
      convert hsum using 1 <;> simp only [map_add] <;> ring
  | mul_X p i hp =>
      have hleft := (lineIdeal K).mul_mem_left (X i) hp
      have hright := (lineIdeal K).mul_mem_left (lineProjection K p)
        (variable_projection_defect_mem K i)
      have hsum := (lineIdeal K).add_mem hleft hright
      convert hsum using 1 <;> simp only [map_mul] <;> ring

/-- 投影的核恰好是实际定义的两生成理想。 -/
theorem lineProjection_kernel : RingHom.ker (lineProjection K) = lineIdeal K := by
  apply le_antisymm
  · intro p hp
    have hzero : lineProjection K p = 0 := hp
    simpa only [hzero, sub_zero p] using polynomial_projection_defect_mem K p
  · exact lineIdeal_le_kernel K

end

end MO100869
end

/- 来源模块：Saturation。 -/
section

/-!
第三坐标未出现在两条线性方程中。投影固定它，因此它在商环中是
非零因子；这给出无关理想饱和的精确代数检验。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable (K : Type*) [Field K] [CharZero K]

/-- 标准射影坐标的饱和性：同一指数的三个坐标幂乘入理想即可恢复原多项式。 -/
def PlaneSaturated {A : Type*} [CommRing A] (I : Ideal (MvPolynomial (Fin 3) A)) : Prop :=
  ∀ p, (∃ n : ℕ, ∀ i : Fin 3, (X i) ^ n * p ∈ I) → p ∈ I

/-- 投影严格固定第三坐标。 -/
theorem lineProjection_third : lineProjection K (X (2 : Fin 3)) = X 2 := by
  simp [lineProjection, projectedVariable]

/-- 乘第三坐标任意次幂不会把理想外的元素送入该理想。 -/
theorem lineIdeal_cancel_third_power (p : planeRing K) (n : ℕ)
    (hp : (X (2 : Fin 3)) ^ n * p ∈ lineIdeal K) : p ∈ lineIdeal K := by
  have hzero : lineProjection K ((X (2 : Fin 3)) ^ n * p) = 0 :=
    lineIdeal_le_kernel K hp
  rw [map_mul, map_pow, lineProjection_third K] at hzero
  have hpow : (X (2 : Fin 3) : planeRing K) ^ n ≠ 0 := pow_ne_zero n (X_ne_zero _)
  have hpzero : lineProjection K p = 0 := (mul_eq_zero.mp hzero).resolve_left hpow
  have hmem : p ∈ RingHom.ker (lineProjection K) := hpzero
  rw [lineProjection_kernel K] at hmem
  exact hmem

/-- 实际两生成理想是饱和理想，不是随意选择的同 Proj 非饱和表示。 -/
theorem lineIdeal_saturated : PlaneSaturated (A := nodalA K) (lineIdeal K) := by
  intro p hp
  obtain ⟨n, hn⟩ := hp
  exact lineIdeal_cancel_third_power K p n (hn 2)

end

end MO100869
end

/- 来源模块：Homogeneity。 -/
section

/-!
使用 Mathlib 的标准总次数分次验证两条方程及其生成理想的齐次性。
这里的次数一是实际嵌入次数，不是对抽象纤维外形的描述。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable (K : Type*) [Field K] [CharZero K]

/-- 本题明确选择所有三个变量次数均为一的标准分次。 -/
instance standardPlaneGrading (A : Type*) [CommRing A] :
    GradedAlgebra (homogeneousSubmodule (Fin 3) A) :=
  MvPolynomial.gradedAlgebra (σ := Fin 3) (R := A)

/-- 第一条方程的两个单项式均为一次。 -/
theorem firstEquation_homogeneous : (firstEquation K).IsHomogeneous 1 := by
  exact (isHomogeneous_C_mul_X (coeff11 K) (0 : Fin 3)).add
    (isHomogeneous_C_mul_X (coeff12 K) (1 : Fin 3))

/-- 第二条方程也为一次齐次式。 -/
theorem secondEquation_homogeneous : (secondEquation K).IsHomogeneous 1 := by
  exact (isHomogeneous_C_mul_X (coeff21 K) (0 : Fin 3)).add
    (isHomogeneous_C_mul_X (coeff22 K) (1 : Fin 3))

/-- 两个齐次生成元使整个理想按标准总次数分次齐次。 -/
theorem lineIdeal_homogeneous :
    (lineIdeal K).IsHomogeneous (homogeneousSubmodule (Fin 3) (nodalA K)) := by
  apply Ideal.homogeneous_span
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · exact ⟨1, firstEquation_homogeneous K⟩
  · exact ⟨1, secondEquation_homogeneous K⟩

end

end MO100869
end

/- 来源模块：FiniteType。 -/
section

/-!
本文件证明节点坐标代数的有限型性质，只是 MO100869 反例构造的辅助引理。
采用显式两个生成元，完全避免预先假设节点代数为 Noetherian 环。
证明不需要特征零；任意域上的粘合条件都适用。
-/

open Polynomial

namespace MO100869

noncomputable section

variable (K : Type*) [Field K]

/--
粘合条件给出精确分解：先除去常数项得到因子 X，再在 1 处求值
得到第二个因子 X - 1。因此余项是第二截面的倍数。
-/
private theorem nodalA_exists_const_add_section_mul (f : K[X]) (hf : f ∈ nodalA K) :
    ∃ q : K[X], f = C (eval 0 f) + secondSection K * q := by
  have hf01 : eval 0 f = eval 1 f := hf
  have hx : (X : K[X]) ∣ f - C (eval 0 f) := by
    simpa using (X_sub_C_dvd_sub_C_eval (p := f) (a := (0 : K)))
  obtain ⟨q, hq⟩ := hx
  have hq1 : IsRoot q (1 : K) := by
    change eval 1 q = 0
    have heval := congrArg (eval (1 : K)) hq
    simpa [← hf01] using heval.symm
  have hx1 : (X - 1 : K[X]) ∣ q := by
    simpa only [map_one] using (dvd_iff_isRoot.mpr hq1)
  obtain ⟨r, hr⟩ := hx1
  refine ⟨r, ?_⟩
  calc
    f = C (eval 0 f) + (f - C (eval 0 f)) := by ring
    _ = C (eval 0 f) + secondSection K * r := by
      rw [hq, hr]
      dsimp [secondSection]
      ring

/--
同时维护两个倍数属于生成子代数的归纳不变量。
乘以 X 时，第一个倍数变成第二个；第二个借助 X² = X + X*(X-1)
化为第二个倍数与两个第一截面因子的和，所以不引入额外生成元。
-/
private theorem section_mul_mem_nodal_adjoin (q : K[X]) :
    secondSection K * q ∈
        Algebra.adjoin K ({secondSection K, X * secondSection K} : Set K[X]) ∧
      (X * secondSection K) * q ∈
        Algebra.adjoin K ({secondSection K, X * secondSection K} : Set K[X]) := by
  let B : Subalgebra K K[X] :=
    Algebra.adjoin K ({secondSection K, X * secondSection K} : Set K[X])
  have ha : secondSection K ∈ B := Algebra.subset_adjoin (by simp)
  have hb : X * secondSection K ∈ B := Algebra.subset_adjoin (by simp)
  change secondSection K * q ∈ B ∧ (X * secondSection K) * q ∈ B
  induction q using Polynomial.induction_on with
  | C c =>
      have hc : C c ∈ B := B.algebraMap_mem c
      exact ⟨B.mul_mem ha hc, B.mul_mem hb hc⟩
  | add p q hp hq =>
      constructor
      · simpa only [mul_add] using B.add_mem hp.1 hq.1
      · simpa only [mul_add] using B.add_mem hp.2 hq.2
  | monomial n c hp =>
      -- 当前 Mathlib 的第三个归纳分支递增单项式次数，需要先展开幂。
      let p : K[X] := C c * X ^ n
      have hstep : C c * X ^ (n + 1) = p * X := by
        dsimp [p]
        rw [pow_succ, mul_assoc]
      rw [hstep]
      change secondSection K * p ∈ B ∧ (X * secondSection K) * p ∈ B at hp
      constructor
      · have hrewrite : secondSection K * (p * X) = (X * secondSection K) * p := by
          ring
        rw [hrewrite]
        exact hp.2
      · have hrewrite :
            (X * secondSection K) * (p * X) =
              (X * secondSection K) * p + secondSection K * (secondSection K * p) := by
          dsimp [secondSection]
          ring
        rw [hrewrite]
        exact B.add_mem hp.2 (B.mul_mem ha hp.1)

/-- 节点坐标代数由 X*(X-1) 与 X²*(X-1) 显式生成。 -/
theorem nodalA_eq_adjoin : nodalA K =
    Algebra.adjoin K ({secondSection K, X * secondSection K} : Set K[X]) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨q, hq⟩ := nodalA_exists_const_add_section_mul K f hf
    rw [hq]
    exact (Algebra.adjoin K
      ({secondSection K, X * secondSection K} : Set K[X])).add_mem
        ((Algebra.adjoin K
          ({secondSection K, X * secondSection K} : Set K[X])).algebraMap_mem (eval 0 f))
        (section_mul_mem_nodal_adjoin K q).1
  · apply Algebra.adjoin_le
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · change eval 0 (secondSection K) = eval 1 (secondSection K)
      simp [secondSection]
    · change eval 0 (X * secondSection K) = eval 1 (X * secondSection K)
      simp [secondSection]

/-- 任意域上的节点坐标代数都是有限型代数，不需要特征零假设。 -/
theorem nodalA_finiteType : Algebra.FiniteType K (nodalA K) := by
  classical
  apply (Subalgebra.fg_iff_finiteType (nodalA K)).mp
  refine ⟨{secondSection K, X * secondSection K}, ?_⟩
  simpa only [Finset.coe_insert, Finset.coe_singleton] using (nodalA_eq_adjoin K).symm

end

end MO100869
end

/- 来源模块：NonPrincipal。 -/
section

/-!
本文件只证明主代理定义的整个三元多项式理想非主。
通过原点取值和前两个变量的一次系数，将任意主生成元降为方程模的循环生成元。
论证不要求假定生成元齐次，也不重新定义系数、方程或理想。
-/

namespace MO100869

noncomputable section

open MvPolynomial

variable (K : Type*) [Field K]

/-- 把三个变量都置为零，得到以节点代数为值的原点代数同态。 -/
def origin : planeRing K →ₐ[nodalA K] nodalA K :=
  aeval (fun _ : Fin 3 => (0 : nodalA K))

/-- 先对前两个变量求偏导，再在原点取值，提取两个一次系数。 -/
def linearCoeffs (p : planeRing K) : nodalA K × nodalA K :=
  (origin K (pderiv (0 : Fin 3) p), origin K (pderiv (1 : Fin 3) p))

@[simp] theorem origin_C (a : nodalA K) : origin K (C a) = a := by
  simp [origin]

@[simp] theorem origin_X (i : Fin 3) : origin K (X i) = 0 := by
  simp [origin]

@[simp] theorem linearCoeffs_zero : linearCoeffs K 0 = 0 := by
  simp [linearCoeffs]

@[simp] theorem linearCoeffs_C (a : nodalA K) : linearCoeffs K (C a) = 0 := by
  simp [linearCoeffs]

/-- 一次系数对加法可加。 -/
theorem linearCoeffs_add (p q : planeRing K) :
    linearCoeffs K (p + q) = linearCoeffs K p + linearCoeffs K q := by
  simp [linearCoeffs, map_add]

/-- 偏导的乘积法则在原点给出一阶系数的精确乘积公式。 -/
theorem linearCoeffs_mul (p q : planeRing K) :
    linearCoeffs K (p * q) =
      origin K p • linearCoeffs K q + origin K q • linearCoeffs K p := by
  -- 显式逐坐标计算，避免交换律在嵌套的标量与乘积上引发过量化简搜索。
  apply Prod.ext
  · change origin K (pderiv (0 : Fin 3) (p * q)) =
      origin K p * origin K (pderiv (0 : Fin 3) q) +
        origin K q * origin K (pderiv (0 : Fin 3) p)
    rw [pderiv_mul, map_add, map_mul, map_mul]
    ring
  · change origin K (pderiv (1 : Fin 3) (p * q)) =
      origin K p * origin K (pderiv (1 : Fin 3) q) +
        origin K q * origin K (pderiv (1 : Fin 3) p)
    rw [pderiv_mul, map_add, map_mul, map_mul]
    ring

/-- 乘以基础代数中的常数，只会对一次系数作相同的标量乘法。 -/
theorem linearCoeffs_C_mul (a : nodalA K) (p : planeRing K) :
    linearCoeffs K (C a * p) = a • linearCoeffs K p := by
  rw [linearCoeffs_mul]
  simp

variable [CharZero K]

@[simp] theorem origin_firstEquation : origin K (firstEquation K) = 0 := by
  simp [firstEquation]

@[simp] theorem origin_secondEquation : origin K (secondEquation K) = 0 := by
  simp [secondEquation]

/-- 第一条方程的一次系数正是第一行显式矩阵系数。 -/
@[simp] theorem linearCoeffs_firstEquation :
    linearCoeffs K (firstEquation K) = (coeff11 K, coeff12 K) := by
  simp [linearCoeffs, firstEquation, origin]

/-- 第二条方程的一次系数正是第二行显式矩阵系数。 -/
@[simp] theorem linearCoeffs_secondEquation :
    linearCoeffs K (secondEquation K) = (coeff21 K, coeff22 K) := by
  simp [linearCoeffs, secondEquation, origin]

/-- 第一行系数是第一条对偶截面在已有方程映射下的像。 -/
private theorem firstEquation_linearCoeffs_mem :
    linearCoeffs K (firstEquation K) ∈ lineEquationModule K := by
  refine ⟨(⟨dualFirst K, dualFirst_mem K⟩ : dualM K), ?_⟩
  rw [linearCoeffs_firstEquation]
  rfl

/-- 第二行系数是第二条对偶截面在已有方程映射下的像。 -/
private theorem secondEquation_linearCoeffs_mem :
    linearCoeffs K (secondEquation K) ∈ lineEquationModule K := by
  refine ⟨(⟨dualSecond K, dualSecond_mem K⟩ : dualM K), ?_⟩
  rw [linearCoeffs_secondEquation]
  rfl

/--
对理想张成作归纳，同时保留原点为零与一次系数属于方程模两个性质。
乘法分支用原点为零消去乘积法则中的交叉项，故允许任意高次的乘数。
-/
theorem lineIdeal_origin_and_linearCoeffs (p : planeRing K) (hp : p ∈ lineIdeal K) :
    origin K p = 0 ∧ linearCoeffs K p ∈ lineEquationModule K := by
  change p ∈ Submodule.span (planeRing K)
    ({firstEquation K, secondEquation K} : Set (planeRing K)) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl
      · exact ⟨origin_firstEquation K, firstEquation_linearCoeffs_mem K⟩
      · exact ⟨origin_secondEquation K, secondEquation_linearCoeffs_mem K⟩
  | zero =>
      exact ⟨map_zero _, by simp⟩
  | add p q hp hq ihp ihq =>
      constructor
      · rw [map_add, ihp.1, ihq.1, add_zero]
      · rw [linearCoeffs_add]
        exact (lineEquationModule K).add_mem ihp.2 ihq.2
  | smul a p hp ih =>
      change origin K (a * p) = 0 ∧ linearCoeffs K (a * p) ∈ lineEquationModule K
      constructor
      · rw [map_mul, ih.1, mul_zero]
      · rw [linearCoeffs_mul, ih.1, zero_smul, add_zero]
        exact (lineEquationModule K).smul_mem (origin K a) ih.2

/--
每个方程模向量都能提升为理想中的显式一次式。
提升的两个系数由对偶扭曲模的真实二生成定理取得，确实属于节点代数。
-/
theorem lineEquationModule_lift (q : nodalA K × nodalA K)
    (hq : q ∈ lineEquationModule K) :
    ∃ p : planeRing K, p ∈ lineIdeal K ∧ linearCoeffs K p = q := by
  obtain ⟨m, rfl⟩ := hq
  obtain ⟨a, b, hab⟩ := dualM_generated_by_two K m.property
  let alpha : dualM K := ⟨dualFirst K, dualFirst_mem K⟩
  let beta : dualM K := ⟨dualSecond K, dualSecond_mem K⟩
  have hm : m = a • alpha + b • beta := by
    apply Subtype.ext
    exact hab
  have hfirst : firstEquation K ∈ lineIdeal K := Ideal.subset_span (by simp)
  have hsecond : secondEquation K ∈ lineIdeal K := Ideal.subset_span (by simp)
  refine ⟨C a * firstEquation K + C b * secondEquation K,
    (lineIdeal K).add_mem
      ((lineIdeal K).mul_mem_left (C a) hfirst)
      ((lineIdeal K).mul_mem_left (C b) hsecond), ?_⟩
  calc
    linearCoeffs K (C a * firstEquation K + C b * secondEquation K) =
        a • (equationMap K) alpha + b • (equationMap K) beta := by
      rw [linearCoeffs_add, linearCoeffs_C_mul, linearCoeffs_C_mul,
        linearCoeffs_firstEquation, linearCoeffs_secondEquation]
      rfl
    _ = (equationMap K) (a • alpha + b • beta) := by
      rw [map_add, map_smul, map_smul]
    _ = (equationMap K) m := by rw [← hm]

/--
整个理想不能由任意一个多项式生成；这里没有对假想生成元施加齐次假设。
若 p = h*F，则 F 的常数项为零使一次系数等于 origin(h) 乘以 F 的一次系数，
结合上一提升定理，将迫使已经证明非循环的方程模变成循环模。
-/
theorem lineIdeal_not_generated_by_one :
    ¬ ∃ F : planeRing K, ∀ p : planeRing K,
      p ∈ lineIdeal K ↔ ∃ a : planeRing K, a * F = p := by
  rintro ⟨F, hF⟩
  have hFmem : F ∈ lineIdeal K := (hF F).mpr ⟨1, one_mul F⟩
  obtain ⟨hFzero, hFcoeff⟩ := lineIdeal_origin_and_linearCoeffs K F hFmem
  apply lineEquationModule_not_cyclic K
  refine ⟨linearCoeffs K F, hFcoeff, ?_⟩
  intro q hq
  obtain ⟨p, hp, hpq⟩ := lineEquationModule_lift K q hq
  obtain ⟨a, ha⟩ := (hF p).mp hp
  refine ⟨origin K a, ?_⟩
  calc
    origin K a • linearCoeffs K F = linearCoeffs K (a * F) := by
      rw [linearCoeffs_mul, hFzero, zero_smul, add_zero]
    _ = linearCoeffs K p := by rw [ha]
    _ = q := hpq

/-- 以 Mathlib 的标准主理想定义表述最终非主结论。 -/
theorem lineIdeal_not_principal : ¬ (lineIdeal K).IsPrincipal := by
  rintro ⟨⟨F, hF⟩⟩
  apply lineIdeal_not_generated_by_one K
  refine ⟨F, ?_⟩
  intro p
  rw [hF]
  exact Ideal.mem_span_singleton'

end

end MO100869
end

/- 来源模块：Fibers。 -/
section

/-!
本文件保留三元多项式环中的完整嵌入，证明任意域值点的纤维理想
由一个非零的一次齐次多项式生成，不以抽象射影空间同构替代理想等式。
系数矩阵的迹为一、行列式为零，保证至少一行可在纤维中充当生成元。
-/

namespace MO100869

noncomputable section

open MvPolynomial

/-- 若第二个元素是第一个的倍数，则二者生成的理想等于第一个的主理想。 -/
private theorem span_pair_eq_singleton_of_mul {R : Type*} [CommSemiring R]
    (p q a : R) (ha : a * p = q) :
    Ideal.span ({p, q} : Set R) = Ideal.span ({p} : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mem_span_singleton'.mpr ⟨a, ha⟩
  · apply Ideal.span_mono
    intro r hr
    have hrp : r = p := Set.mem_singleton_iff.mp hr
    rw [hrp]
    simp

/--
域上秩一且迹为一的二阶矩阵给出一个非零一次齐次生成元。
只在当前分支已经证明非零的对角系数上作除法，故不额外限制目标域特征。
-/
private theorem fiber_matrix_principal (F : Type*) [Field F] (e f g h : F)
    (htrace : e + h = 1) (hdet : e * h = f * g) :
    ∃ G : MvPolynomial (Fin 3) F, G ≠ 0 ∧ G.IsHomogeneous 1 ∧
      Ideal.span ({C e * X (0 : Fin 3) + C f * X 1, C g * X (0 : Fin 3) + C h * X 1} :
        Set (MvPolynomial (Fin 3) F)) = Ideal.span {G} := by
  let P : MvPolynomial (Fin 3) F := C e * X (0 : Fin 3) + C f * X 1
  let Q : MvPolynomial (Fin 3) F := C g * X (0 : Fin 3) + C h * X 1
  change ∃ G : MvPolynomial (Fin 3) F, G ≠ 0 ∧ G.IsHomogeneous 1 ∧
    Ideal.span ({P, Q} : Set (MvPolynomial (Fin 3) F)) = Ideal.span {G}
  by_cases he : e = 0
  · have hh : h ≠ 0 := by
      have hh1 : h = 1 := by simpa [he] using htrace
      rw [hh1]
      exact one_ne_zero
    have hfh : (f / h) * h = f := div_mul_cancel₀ f hh
    have hfg : (f / h) * g = e := by
      apply mul_right_cancel₀ hh
      calc
        ((f / h) * g) * h = ((f / h) * h) * g := by ring
        _ = f * g := by rw [hfh]
        _ = e * h := hdet.symm
    have hmul : C (f / h) * Q = P := by
      dsimp [P, Q]
      calc
        C (f / h) * (C g * X (0 : Fin 3) + C h * X 1) =
            C ((f / h) * g) * X (0 : Fin 3) + C ((f / h) * h) * X 1 := by
          rw [map_mul, map_mul]
          ring
        _ = C e * X (0 : Fin 3) + C f * X 1 := by rw [hfg, hfh]
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro hzero
      have hvalue := congrArg
        (fun p : MvPolynomial (Fin 3) F =>
          aeval (fun i : Fin 3 => if i = 1 then (1 : F) else 0) p) hzero
      apply hh
      simpa [Q] using hvalue
    · exact (isHomogeneous_C_mul_X g (0 : Fin 3)).add
        (isHomogeneous_C_mul_X h (1 : Fin 3))
    · calc
        Ideal.span ({P, Q} : Set (MvPolynomial (Fin 3) F)) = Ideal.span {Q, P} := by
          rw [Set.pair_comm P Q]
        _ = Ideal.span {Q} := span_pair_eq_singleton_of_mul Q P (C (f / h)) hmul
  · have hge : (g / e) * e = g := div_mul_cancel₀ g he
    have hgf : (g / e) * f = h := by
      apply mul_right_cancel₀ he
      calc
        ((g / e) * f) * e = ((g / e) * e) * f := by ring
        _ = g * f := by rw [hge]
        _ = h * e := by simpa only [mul_comm] using hdet.symm
    have hmul : C (g / e) * P = Q := by
      dsimp [P, Q]
      calc
        C (g / e) * (C e * X (0 : Fin 3) + C f * X 1) =
            C ((g / e) * e) * X (0 : Fin 3) + C ((g / e) * f) * X 1 := by
          rw [map_mul, map_mul]
          ring
        _ = C g * X (0 : Fin 3) + C h * X 1 := by rw [hge, hgf]
    refine ⟨P, ?_, ?_, ?_⟩
    · intro hzero
      have hvalue := congrArg
        (fun p : MvPolynomial (Fin 3) F =>
          aeval (fun i : Fin 3 => if i = 0 then (1 : F) else 0) p) hzero
      apply he
      simpa [P] using hvalue
    · exact (isHomogeneous_C_mul_X e (0 : Fin 3)).add
        (isHomogeneous_C_mul_X f (1 : Fin 3))
    · exact span_pair_eq_singleton_of_mul P Q (C (g / e)) hmul

variable (K : Type*) [Field K] [CharZero K]

/--
任意域值点上的完整纤维理想，是由一个非零一次齐次多项式生成的主理想。
结论在原有三个变量中给出理想的精确等式，不需要极大理想或代数几何 API。
-/
theorem lineIdeal_fiber_principal (F : Type*) [Field F] (φ : nodalA K →+* F) :
    ∃ G : MvPolynomial (Fin 3) F, G ≠ 0 ∧ G.IsHomogeneous 1 ∧
      Ideal.map (MvPolynomial.map φ) (lineIdeal K) = Ideal.span {G} := by
  have htrace : φ (coeff11 K) + φ (coeff22 K) = 1 := by
    simpa only [map_add, map_one] using congrArg φ (coefficient_trace K)
  have hdet : φ (coeff11 K) * φ (coeff22 K) = φ (coeff12 K) * φ (coeff21 K) := by
    simpa only [map_mul] using congrArg φ (coefficient_determinant K)
  have hmap : Ideal.map (MvPolynomial.map φ) (lineIdeal K) =
      Ideal.span ({C (φ (coeff11 K)) * X (0 : Fin 3) + C (φ (coeff12 K)) * X 1,
        C (φ (coeff21 K)) * X (0 : Fin 3) + C (φ (coeff22 K)) * X 1} :
          Set (MvPolynomial (Fin 3) F)) := by
    simp only [lineIdeal, Ideal.map_span, Set.image_pair, firstEquation, secondEquation,
      map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
  obtain ⟨G, hG, hhomogeneous, hspan⟩ := fiber_matrix_principal F
    (φ (coeff11 K)) (φ (coeff12 K)) (φ (coeff21 K)) (φ (coeff22 K)) htrace hdet
  exact ⟨G, hG, hhomogeneous, hmap.trans hspan⟩

end

end MO100869
end

/- 来源模块：CounterexampleCore。 -/
section

/-!
装配已验证条件；本模块明确保留尚待独立模块提供的三图平坦性作为参数。
它是条件引理，不代表完整反例已经通过。
基础域固定为复数，只作为一般全称断言的一个合法见证；原断言本身
仍量化任意代数闭域与任意有限生成代数，不增加整环或特征零前提。
-/

namespace MO100869

noncomputable section

open MvPolynomial

/-- 标准齐次理想定义与声明中逐齐次分量的表述一致。 -/
theorem lineIdeal_statement_homogeneous :
    OMA.S_mo_100869.planeHomogeneous (A := nodalA ℂ) (lineIdeal ℂ) := by
  intro p hp n
  exact MvPolynomial.homogeneousComponent_mem_of_mem (lineIdeal_homogeneous ℂ) hp n

/-- 在每个极大理想的剩余域上使用完整三坐标纤维理想等式。 -/
theorem lineIdeal_statement_fibers :
    OMA.S_mo_100869.closedPlaneCurveFibers (A := nodalA ℂ) (lineIdeal ℂ) 1 := by
  intro m hm
  have : m.IsMaximal := hm
  letI : Field (nodalA ℂ ⧸ m) := Ideal.Quotient.field m
  exact lineIdeal_fiber_principal ℂ (nodalA ℂ ⧸ m) (Ideal.Quotient.mk m)

/-- 全部原始条件成立，但理想不是主理想，所以一般全局方程断言为假。 -/
theorem counterexample_of_flatCharts
    (hflat : OMA.S_mo_100869.flatStandardCharts (A := nodalA ℂ) (lineIdeal ℂ)) :
    ¬ OMA.S_mo_100869.globalEquationAssertion := by
  intro h
  have hhom := lineIdeal_statement_homogeneous
  have hsat : OMA.S_mo_100869.planeSaturated (A := nodalA ℂ) (lineIdeal ℂ) :=
    lineIdeal_saturated ℂ
  have hfibers := lineIdeal_statement_fibers
  obtain ⟨F, _hdegree, hF⟩ :=
    h ℂ (nodalA ℂ) (nodalA_finiteType ℂ) (lineIdeal ℂ) 1 (by decide)
      hhom hsat hflat hfibers
  apply lineIdeal_not_generated_by_one ℂ
  refine ⟨F, ?_⟩
  intro p
  rw [hF]
  exact Ideal.mem_span_singleton'

end

end MO100869
end

/- 来源模块：ChartFlat。 -/
section

/-!
三个标准仿射图的平坦性。

对第 i 个图，将自由多项式环在投影坐标 Q(Xᵢ) 处局部化，再将每个
坐标 Q(Xⱼ) 同时除以 Q(Xᵢ)。两条一次关系因共同缩放而继续为零，
第 i 个坐标变成一。图的坐标环因此成为该平坦局部化的 A 模回缩。
这里的结论就是三个 Xi=1 去齐次图的模平坦性，不使用 Proj API。
-/

namespace MO100869

noncomputable section

/--
在抽象系数环上证明归一化回缩给出的标准图平坦性。

整个商代数构造先在这里完成，最终只把模平坦性的结论应用到具体节点环。
这样不需要在嵌套多项式的 Ring/Semiring 实例之间反复展开商同态。
-/
theorem normalized_chart_flat {A : Type*} [CommRing A]
    (Q : MvPolynomial (Fin 3) A →ₐ[A] MvPolynomial (Fin 3) A)
    (I : Ideal (MvPolynomial (Fin 3) A)) (i : Fin 3)
    (f : MvPolynomial (Fin 3) A →ₐ[A] Localization.Away (Q (MvPolynomial.X i)))
    (hkill : ∀ p, p ∈ I ⊔ Ideal.span {MvPolynomial.X i - 1} → f p = 0)
    (hvariable : ∀ j : Fin 3,
      f (MvPolynomial.X j) =
        algebraMap (MvPolynomial (Fin 3) A) (Localization.Away (Q (MvPolynomial.X i)))
          (Q (MvPolynomial.X j)) * IsLocalization.Away.invSelf (Q (MvPolynomial.X i)))
    (hprojection : ∀ j : Fin 3, MvPolynomial.X j - Q (MvPolynomial.X j) ∈ I) :
    Module.Flat A (MvPolynomial (Fin 3) A ⧸ (I ⊔ Ideal.span {MvPolynomial.X i - 1})) := by
  let H : Ideal (MvPolynomial (Fin 3) A) := I ⊔ Ideal.span {MvPolynomial.X i - 1}
  let B := MvPolynomial (Fin 3) A ⧸ H
  let T := Localization.Away (Q (MvPolynomial.X i))
  let π : MvPolynomial (Fin 3) A →ₐ[A] B :=
    Ideal.Quotient.mkₐ (A := MvPolynomial (Fin 3) A) A H
  let sectionMap : B →ₐ[A] T :=
    Ideal.Quotient.liftₐ (R₁ := A) (A := MvPolynomial (Fin 3) A) (B := T) H f hkill
  have hxi : π (MvPolynomial.X i) = 1 := by
    apply sub_eq_zero.mp
    change Ideal.Quotient.mk H (MvPolynomial.X i - 1) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (le_sup_right : Ideal.span {MvPolynomial.X i - 1} ≤ H)
      (Ideal.subset_span (by simp))
  have hproj (j : Fin 3) : π (Q (MvPolynomial.X j)) = π (MvPolynomial.X j) := by
    symm
    apply Ideal.Quotient.eq.mpr
    exact (le_sup_left : I ≤ H) (hprojection j)
  have hdenom : π (Q (MvPolynomial.X i)) = 1 := (hproj i).trans hxi
  let r : T →ₐ[A] B :=
    IsLocalization.Away.liftAlgHom (A := A) (R := MvPolynomial (Fin 3) A)
      (S := T) (P := B) (f := π) (Q (MvPolynomial.X i))
      (by rw [hdenom]; exact isUnit_one)
  have hr (p : MvPolynomial (Fin 3) A) :
      r (algebraMap (MvPolynomial (Fin 3) A) T p) = π p := by
    simp [r, IsLocalization.Away.liftAlgHom_apply]
  have hinv : r (IsLocalization.Away.invSelf (Q (MvPolynomial.X i))) = 1 := by
    have h := congrArg r
      (IsLocalization.Away.mul_invSelf (S := T) (Q (MvPolynomial.X i)))
    simpa only [map_mul, map_one, hr, hdenom, one_mul] using h
  have hcomp : r.comp f = π := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, hvariable, map_mul, hinv, mul_one]
    exact (hr (Q (MvPolynomial.X j))).trans (hproj j)
  have hsplit : r.comp sectionMap = AlgHom.id A B := by
    apply AlgHom.ext
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective
      (A := MvPolynomial (Fin 3) A) A H q
    change r (f p) = π p
    exact AlgHom.congr_fun hcomp p
  have : Module.Flat A T := by infer_instance
  exact Module.Flat.of_retract sectionMap.toLinearMap r.toLinearMap
    (congrArg AlgHom.toLinearMap hsplit)

variable (K : Type*) [Field K] [CharZero K]

open MvPolynomial

/-- 第 i 个标准图：在原来的两条关系之外再加入 Xi=1。 -/
def chartIdeal (i : Fin 3) : Ideal (planeRing K) :=
  lineIdeal K ⊔ Ideal.span {X i - 1}

/-- 标准图的实际坐标商环，保持原题给定的嵌入坐标。 -/
abbrev chartRing (i : Fin 3) := planeRing K ⧸ chartIdeal K i

/-- 局部化自由多项式环，而不是局部化尚待证明平坦的商环。 -/
abbrev chartLocalization (i : Fin 3) :=
  Localization.Away (lineProjection K (X i))

/-- 归一化同态：所有投影坐标共同乘以同一个分母逆元。 -/
def chartNormalization (i : Fin 3) :
    planeRing K →ₐ[nodalA K] chartLocalization K i :=
  aeval fun j =>
    algebraMap (planeRing K) (chartLocalization K i) (lineProjection K (X j)) *
      IsLocalization.Away.invSelf (lineProjection K (X i))

/-- 变量的像直接给出后续回缩所需的归一化公式。 -/
@[simp] theorem chartNormalization_X (i j : Fin 3) :
    chartNormalization K i (X j) =
      algebraMap (planeRing K) (chartLocalization K i) (lineProjection K (X j)) *
        IsLocalization.Away.invSelf (lineProjection K (X i)) :=
  aeval_X _ _

/-- 归一化固定基础代数的系数，沿实际的代数塔送入局部化。 -/
@[simp] theorem chartNormalization_C (i : Fin 3) (a : nodalA K) :
    chartNormalization K i (C a) =
      algebraMap (planeRing K) (chartLocalization K i) (C a) := by
  rw [chartNormalization, aeval_C]
  exact (IsScalarTower.algebraMap_apply
    (nodalA K) (planeRing K) (chartLocalization K i) a).symm

/-- 一次式只多出一个共同逆元；不把这个公式错误推广到任意次数。 -/
theorem chartNormalization_linear (i j l : Fin 3) (a b : nodalA K) :
    chartNormalization K i (C a * X j + C b * X l) =
      algebraMap (planeRing K) (chartLocalization K i)
        (lineProjection K (C a * X j + C b * X l)) *
          IsLocalization.Away.invSelf (lineProjection K (X i)) := by
  simp only [map_add, map_mul, chartNormalization_C, chartNormalization_X,
    lineProjection, aeval_C, aeval_X, algebraMap_eq]
  ring

/-- 第一条原始一次方程在归一化后仍为零。 -/
theorem chartNormalization_first (i : Fin 3) :
    chartNormalization K i (firstEquation K) = 0 := by
  change chartNormalization K i
    (C (coeff11 K) * X 0 + C (coeff12 K) * X 1) = 0
  rw [chartNormalization_linear]
  change algebraMap (planeRing K) (chartLocalization K i)
    (lineProjection K (firstEquation K)) * _ = 0
  rw [lineProjection_first, map_zero, zero_mul]

/-- 第二条方程与第一条使用同一逆元，因此同样被消去。 -/
theorem chartNormalization_second (i : Fin 3) :
    chartNormalization K i (secondEquation K) = 0 := by
  change chartNormalization K i
    (C (coeff21 K) * X 0 + C (coeff22 K) * X 1) = 0
  rw [chartNormalization_linear]
  change algebraMap (planeRing K) (chartLocalization K i)
    (lineProjection K (secondEquation K)) * _ = 0
  rw [lineProjection_second, map_zero, zero_mul]

/-- 除掉投影坐标之后，图中指定的坐标恰好等于一。 -/
theorem chartNormalization_self (i : Fin 3) :
    chartNormalization K i (X i) = 1 := by
  rw [chartNormalization_X]
  exact IsLocalization.Away.mul_invSelf _

/-- 两条一次关系和 Xi-1 均在归一化同态的核中。 -/
theorem chartIdeal_le_normalization_kernel (i : Fin 3) :
    chartIdeal K i ≤ RingHom.ker (chartNormalization K i) := by
  apply sup_le
  · apply Ideal.span_le.mpr
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl
    · exact chartNormalization_first K i
    · exact chartNormalization_second K i
  · apply Ideal.span_le.mpr
    intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    change chartNormalization K i (X i - 1) = 0
    rw [map_sub, chartNormalization_self, map_one, sub_self]

/-- 每个实际去齐次图都满足归一化回缩定理的全部条件。 -/
theorem chartRing_flat (i : Fin 3) : Module.Flat (nodalA K) (chartRing K i) := by
  exact normalized_chart_flat (A := nodalA K) (lineProjection K) (lineIdeal K) i
    (chartNormalization K i) (fun _ hp => chartIdeal_le_normalization_kernel K i hp)
    (chartNormalization_X K i) (variable_projection_defect_mem K)

set_option synthInstance.maxHeartbeats 100000 in
/-- 完整保留三个坐标图的全称量词，不以整体齐次商环平坦性替代。 -/
theorem lineIdeal_flatCharts :
    ∀ i : Fin 3,
      Module.Flat (nodalA K)
        (planeRing K ⧸ (lineIdeal K ⊔ Ideal.span {X i - 1})) := by
  intro i
  exact chartRing_flat K i

end

end MO100869
end

/- 来源模块：Counterexample。 -/
section

/-!
把三图平坦性真正代入总装引理，得到不再带未闭合条件的完整反例。
-/

namespace MO100869

/-- 原题第一问的全局方程断言为假；全部前提已由构造的独立定理提供。 -/
theorem globalEquationAssertion_false : ¬ OMA.S_mo_100869.globalEquationAssertion := by
  exact counterexample_of_flatCharts (lineIdeal_flatCharts ℂ)

end MO100869
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_100869.main) := by
  exact MO100869.globalEquationAssertion_false
