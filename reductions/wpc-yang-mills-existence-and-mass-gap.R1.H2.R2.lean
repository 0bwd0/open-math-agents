import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1
import Mathlib
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Matrix MeasureTheory Set Function
open scoped MeasureTheory Topology BigOperators Classical Matrix.Norms.L2Operator
open Metric Bornology

set_option linter.style.haveILetI false

-- Credit: @JingyuanZhao

/-!
# Self-contained Wilson/reconstruction reduction of
# wpc-yang-mills-existence-and-mass-gap.R1.H2

This single file is self-contained (it imports only the already-merged R1
reduction and `Mathlib`) and carries, in one namespace, three pieces that
together form the current frontier of the Yang-Mills open core:

1. **The R2 split** of the open core `R1.H2` into a constructible layer `H1`
   ("a regular Wilson family exists for every simple gauge group") and a
   reduced open leaf `H2` ("given such a family, build the hierarchy with
   OPE, curvature-field content, translation-stress tensor, and a discrete
   mass gap"), with the kernel-provable reassembly `main : H1 -> H2 -> R1.H2`.

2. **The constructive closure of `H1`.** An explicit Wilson family
   `Construct.C` (period = denominator = N+1, beta N p = log(N+1), constant
   insertion, probability Haar measure on the compact group `g.image`) whose
   regularity `Construct.C_reg` is proved by the kernel. The single
   nontrivial ingredient is Heine-Borel compactness of the ambient unitary
   group `U(n+1)` (a closed, operator-norm-bounded subset of the proper
   finite-dimensional space `Matrix (Fin (n+1)) C`; a unitary has C*-operator
   norm 1), from which `g.image` inherits compactness as a closed subgroup.
   This is a standard fact, not the open frontier.

3. **The R3 split** of the open leaf `H2` into three smaller open pillars
   (`R3.H1` reconstruction, `R3.H2` field-content, `R3.H3` mass-gap) with a
   kernel-provable reassembly `R3.main`. The three R3 leaves are left open,
   matching the genuinely open content of the Clay problem; the reduction
   reorganizes the frontier into three independently attackable pillars.

4. **The R4 split** of the deepest R3 leaf `R3.H1` (the Wightman
   reconstruction, i.e. `T.Properties order`) along its four fields into
   four smaller open pillars (`R4.H1` Wilson convergence, `R4.H2` Wightman
   reconstruction, `R4.H3` operator-product expansion, `R4.H4` non-free
   short-distance test) with a kernel-provable reassembly `R4.main`.

5. **The R5 split** of the deepest R4 leaf `R4.H1` (Wilson convergence, i.e.
   the `wilson` field of `T.Properties order`) into three open pillars along
   the three conjuncts of `C.Converges` (`R5.H1` volume-growth part,
   `R5.H2` pointwise-row part, `R5.H3` endpoint limit) with a
   kernel-provable reassembly `R5.main`. The three R5 leaves are left open;
   `R5.H3` reassembles the full Wilson convergence `R4.wilsonField`.

6. **The R6 split** of the mass-gap leaf `R3.H3` into two open pillars along
   the two conjuncts of the discrete spectral gap: `R6.H1` (the positive
   energy-momentum projection vanishes below the gap `1/(k+1)`), and `R6.H2`
   (the projection is non-zero at a finite energy `m+1`, completing
   `R3.FullHierarchyTarget g`), with a kernel-provable reassembly `R6.main`.

7. **The R7 split** of the field-content leaf `R3.H2` into two open pillars
   separating the two independent physical axioms it bundles: `R7.H1`
   (local gauge-invariant curvature-polynomial field content
   `HasCurvatureFieldContent`) and `R7.H2` (the local stress tensor that
   generates translations by its Ward identity `HasTranslationStressTensor`),
   with a kernel-provable reassembly `R7.main`.

8. **The `amplitudePositive` closure.** The coefficient
   `3 * finrank(R, lieAlgebra) / pi^4` appearing in the `amplitudePositive`
   conjunct of the non-free `TraceTest` (`R4.H4`) is positive, proved from
   `g.IsSimple`: the Lie algebra of a simple gauge group is a non-zero real
   subspace, so its `finrank` is at least one. This closes one concrete
   conjunct of the deepest open leaf; the remaining conjuncts of `TraceTest`
   (the centered-vacuum trace, the short-distance limit, and the Wick-term
   exclusion) remain open and are not touched.

9. **The R8 split** of the non-free leaf `R4.H4` (`T.TraceTest`) into its
   three open conjuncts: with the `amplitudePositive` conjunct already closed
   above, the full `T.TraceTest` is restated as the conjunction of the three
   genuinely open conjuncts (`centered`, `shortDistance`, `excludes`) plus the
   closed coefficient, with a kernel-provable reassembly `R8.main`.

10. **The R9 split** of the OPE leaf `R4.H3` (`T.OperatorProductExpansion`)
    into its two fields: `R9.H1` the OPE `coefficients` bound and `R9.H2` the
    truncated-expansion `remainder` bound, with a kernel-provable reassembly
    `R9.main`.

11. **The OPE `coefficients` engines.** Two pure-Mathlib lemmas in
    `OPEconsequences` that bear directly on the OPE `coefficients` leaf
    `R9.H1`: `rpow_tendsto_zero` closes the decaying right-hand side
    `r^p -> 0` as `r -> 0+` for `p > 0` (the decay regime of the coefficient
    bound), and `within_degenerate` proves that, for a multi-insertion
    operator in the regime `η > 2*M`, the bound's premise `Within` is vacuous
    for every configuration, so the coefficient estimate holds *ex falso*
    there.  Both are kernel-closed; the `coefficients` bound and the
    `remainder` bound (the genuine OPE content) remain open.

12. **The Wilson `mesh` decay engine.** The lemma `WilsonConvergence.mesh`
    closes the mesh-direction decay `C.mesh N -> 0` as `N -> ∞`: because
    `C.denominator : ℕ -> ℕ+` is strictly increasing (`denominatorStrict`),
    the denominator value `(C.denominator N).val` tends to `+∞` in `ℕ`
    (`StrictMono.tendsto_atTop`); lifting to `ℝ` and inverting gives
    `C.mesh N = ((C.denominator N).val : ℝ)⁻¹ -> 0`.  This is the analytic
    precondition for the Wilson `smear` term
    `C.smear N p v t = (C.mesh N)^(4n) · (...)` to vanish in the mesh-
    direction of the Wilson convergence leaf `R5.H1` (the volume-growth /
    mesh part of `C.Converges`).  The convergence statement `C.Converges`
    itself (the infinite-volume and pointwise-row limits) remains open.

13. **The Wilson `smear` mesh-prefactor engine.** The lemma
    `WilsonSmear.smearPrefactor` closes the mesh-prefactor decay
    `(C.mesh N : ℂ)^(4*n) -> 0` as `N -> ∞` for at least one insertion
    (`n ≥ 1`).  It composes three closed layers: `C.mesh N -> 0` in `ℝ`
    (`WilsonConvergence.mesh`), the real-to-complex embedding is continuous
    (`Complex.continuous_ofReal`), and the `4n`-th power is continuous
    (`continuous_pow`) with value `0^(4n) = 0` (`zero_pow`, since `4n ≠ 0`).
    This isolates exactly which part of the Wilson smear term
    `C.smear N p v t = (C.mesh N : ℂ)^(4n) · (finite sum)` decays in the
    mesh direction: the mesh prefactor.  The lattice sum itself (and hence
    whether the whole smear converges) remains the open Wilson convergence
    content of the leaf `R5.H2`.

Kernel-verified under the Lean 4.33.1 toolchain: this module builds clean
(no sorry, no warnings). The constructive `H1` proof, all reassembly
theorems, the `amplitudePositive` closure, the two OPE `coefficients`
engines (`rpow_tendsto_zero`, `within_degenerate`), and the Wilson `mesh`
decay engine (`WilsonConvergence.mesh`), and the Wilson `smear`
mesh-prefactor engine (`WilsonSmear.smearPrefactor`) are closed by the
kernel; only the R3, R4, R5, R6, R7, R8, and R9 leaf definitions remain open.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2

--
-- 1. The R2 split: the constructible layer and the reduced open leaf.
--

/-- A regular Wilson lattice family exists for every simple gauge group. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C

/-- From the existence of a regular Wilson family for `g`, reconstruct the
    full hierarchy with OPE, curvature-field content, translation-stress
    tensor, and the discrete spectral mass-gap condition. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      ∃ k m : ℕ,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

/-- The two layers reassemble `R1.H2` by composition (kernel-provable). -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H2 :=
  fun h1 h2 g hn hg => h2 g hn hg (h1 g hn hg)

--
-- 2. Constructive closure of H1: an explicit regular Wilson family.
--

namespace Construct

/-- Heine-Borel compactness of the ambient unitary group `U(n+1)`: closed,
    operator-norm-bounded subset of the proper finite-dimensional space. -/
noncomputable instance unitaryGroupCompact (n : ℕ) :
    CompactSpace (Matrix.unitaryGroup (Fin (n + 1)) ℂ) := by
  let m := n + 1
  let M : Type := Matrix (Fin m) (Fin m) ℂ
  have hProper : ProperSpace M := by infer_instance
  haveI := hProper
  have hEq : (Matrix.unitaryGroup (Fin m) ℂ : Set M) = {A : M | A * star A = 1} :=
    Set.ext fun A => Matrix.mem_unitaryGroup_iff
  have hClosed : IsClosed {A : M | A * star A = 1} :=
    IsClosed.preimage (Continuous.mul continuous_id continuous_star) isClosed_singleton
  have hBounded : IsBounded {A : M | A * star A = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : M)]
    refine ⟨1, fun A hA => ?_⟩
    have hm : A ∈ Matrix.unitaryGroup (Fin m) ℂ := Matrix.mem_unitaryGroup_iff.mpr hA
    have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hm
    have hnorm : ‖A‖ = 1 := CStarRing.norm_of_mem_unitary ⟨h1, hA⟩
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, hnorm]
  have hCompact : IsCompact {A : M | A * star A = 1} :=
    Metric.isCompact_of_isClosed_isBounded hClosed hBounded
  rw [← hEq] at hCompact
  exact isCompact_iff_compactSpace.mp hCompact

/-- `g.image` is a closed subgroup of the compact group `U(n+1)`, hence compact. -/
noncomputable instance imageCompact (g : GaugeGroup) : CompactSpace ↥g.image :=
  isCompact_iff_compactSpace.mp (IsClosed.isCompact g.imageClosed)

variable {g : GaugeGroup}

/-- The positive compact `K0 = univ` used to normalize the Haar measure. -/
noncomputable def probHaarK0 (g : GaugeGroup) : TopologicalSpace.PositiveCompacts ↥g.image :=
  ⟨⟨univ, isCompact_univ⟩, by rw [interior_univ]; exact ⟨1, trivial⟩⟩

/-- A probability Haar measure on the compact group `g.image`. -/
noncomputable def probHaar (g : GaugeGroup) : Measure ↥g.image :=
  Measure.haarMeasure (Construct.probHaarK0 g)

noncomputable def C (g : GaugeGroup) : WilsonFamily g where
  period := fun N => ⟨N + 1, Nat.zero_lt_succ N⟩
  denominator := fun N => ⟨N + 1, Nat.zero_lt_succ N⟩
  periodStrict := fun N M hNM => Nat.succ_lt_succ hNM
  denominatorStrict := fun N M hNM => Nat.succ_lt_succ hNM
  beta (N p) := Real.log (Nat.cast (N + 1) : ℝ)
  haar := Construct.probHaar g
  probability := by
    dsimp only [Construct.probHaar]
    refine ⟨?_⟩
    exact Measure.haarMeasure_self
  invariantHaar := by
    dsimp only [Construct.probHaar]
    infer_instance
  Token := Unit
  insertion (N p : ℕ) (_ : Unit)
      (x : Site (⟨p + 1, Nat.zero_lt_succ p⟩ * ⟨N + 1, Nat.zero_lt_succ N⟩))
      (_ : Configuration g (⟨p + 1, Nat.zero_lt_succ p⟩ * ⟨N + 1, Nat.zero_lt_succ N⟩)) : ℂ := 1

/-- WilsonRegularity of the explicit family. -/
theorem C_reg (g : GaugeGroup) : WilsonRegularity (Construct.C g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- running: for N ≥ 1 the ratio beta / log(mesh N)⁻¹ is exactly 1, slope = 1
    refine ⟨1, by norm_num, fun ε hε => ?_⟩
    have hforall : ∀ N : ℕ, 1 ≤ N → ∀ p : ℕ,
        |(Construct.C g).beta N p / Real.log ((Construct.C g).mesh N)⁻¹ - 1| < ε := by
      intro N hN p
      have hpos : 1 < (Nat.cast (N + 1) : ℝ) := by norm_cast; omega
      have hnz : Real.log (Nat.cast (N + 1) : ℝ) ≠ 0 :=
        (Real.log_pos hpos).ne'
      have hlogden : Real.log ((Construct.C g).mesh N)⁻¹ = Real.log (Nat.cast (N + 1) : ℝ) := by
        have hmesh : ((Construct.C g).mesh N)⁻¹ = (Nat.cast (N + 1) : ℝ) := by
          dsimp only [Construct.C, WilsonFamily.mesh]
          field_simp [show (Nat.cast (N + 1) : ℝ) ≠ 0 from by norm_cast]
          norm_cast
        rw [hmesh]
      have hb : (Construct.C g).beta N p = Real.log (Nat.cast (N + 1) : ℝ) := by
        dsimp only [Construct.C]
      have hratio : (Construct.C g).beta N p / Real.log ((Construct.C g).mesh N)⁻¹ = 1 := by
        rw [hb, hlogden]
        exact div_self hnz
      rw [hratio]
      have : |(1 : ℝ) - 1| = 0 := by norm_num
      rw [this]
      exact hε
    filter_upwards [Filter.Ici_mem_atTop (1 : ℕ)] with N hN
    intro p
    exact hforall N hN p
  · intro N p v x
    dsimp only [Construct.C]
    exact continuous_const
  · intro N p v x t U
    dsimp only [Construct.C]
  · intro v
    refine ⟨∅, fun N p x U V _ => ?b⟩
    dsimp only [Construct.C]

/-- Existence of a regular Wilson family for every simple gauge group (H1).
    The explicit family `Construct.C` is regular. -/
theorem h1_closure : H1 := by
  intro g hn hg
  exact ⟨Construct.C g, Construct.C_reg g⟩

end Construct

--
-- 3. The R3 split: the open leaf H2 into three open pillars.
--

namespace R3

/-- The target reassembled by `R3.main`, restated for readability. -/
abbrev FullHierarchyTarget (g : GaugeGroup) : Prop :=
  ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      ∃ k m : ℕ,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

/-- Reconstruction leaf: from a regular Wilson family, build a `Hierarchy`
    satisfying `T.Properties order` (Wilson convergence, Wightman
    reconstruction, OPE, and the non-free `TraceTest`). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order

/-- Field-content leaf: on a `T` already satisfying `T.Properties order`,
    add the curvature-field content and the translation stress tensor. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C, T.Properties order) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T

/-- Mass-gap leaf: on a `T` with `Properties`, curvature content, and the
    translation stress tensor, add the discrete positive finite mass gap. -/
def H3 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T) →
    FullHierarchyTarget g

/-- The three leaves reassemble the reduced open leaf `H2` by pure
    composition. Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → H3 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.H2 := by
  intro h1 h2 h3 g hn hg hreg
  have A1 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, T.Properties order :=
    h1 g hn hg hreg
  have A2 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
          HasTranslationStressTensor T :=
    h2 g hn hg A1
  -- `h3 g hn hg A2` is exactly `FullHierarchyTarget g`, which is
  -- definitionally the target of `R2.H2` after the premise `hreg` is
  -- discharged.
  exact h3 g hn hg A2

end R3

--
-- 4. The R4 split: the reconstruction leaf R3.H1 into four open pillars.
--

namespace R4

/-- The Wilson field of `T.Properties order`, stated as its raw type so the
    leaf can be handled before the full `Properties` structure is assembled. -/
def wilsonField (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) : Prop :=
  C.Converges order (fun v => T.correlation none (T.project ∘ v))

/-- Wilson-leaf: from a regular Wilson family, obtain a `Hierarchy` whose
    Wilson convergence holds (`T.Properties order`'s `wilson` field). -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, wilsonField g C order T

/-- Reconstruction-leaf: on a `T` with Wilson convergence, add the full
    Wightman reconstruction (`T.Reconstructed`). -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, wilsonField g C order T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, wilsonField g C order T ∧ T.Reconstructed

/-- OPE-leaf: on a `T` with Wilson convergence and the Wightman
    reconstruction, add the operator-product expansion
    (`T.OperatorProductExpansion`). -/
def H3 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, wilsonField g C order T ∧ T.Reconstructed) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, wilsonField g C order T ∧ T.Reconstructed ∧
        T.OperatorProductExpansion

/-- Non-free-leaf: on a `T` with Wilson convergence, the Wightman
    reconstruction, and the OPE, add the non-free short-distance test
    (`T.TraceTest`), reassembling the full `T.Properties order`. -/
def H4 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, wilsonField g C order T ∧ T.Reconstructed ∧
        T.OperatorProductExpansion) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order

/-- The four leaves reassemble the R3 reconstruction leaf `R3.H1` by pure
    composition. Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.R3.H1 := by
  intro h1 h2 h3 h4 g hn hg hreg
  have A1 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, wilsonField g C order T :=
    h1 g hn hg hreg
  have A2 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, wilsonField g C order T ∧ T.Reconstructed :=
    h2 g hn hg A1
  have A3 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, wilsonField g C order T ∧ T.Reconstructed ∧
          T.OperatorProductExpansion :=
    h3 g hn hg A2
  -- `h4 g hn hg A3` is exactly `R3.H1`'s target: a `T` with the full
  -- `T.Properties order`.
  exact h4 g hn hg A3

end R4

--
-- 5. The R5 split: the Wilson leaf R4.H1 into three open pillars.
--

namespace R5

/-- Volume-growth part of the Wilson convergence: for every insertion data
    and separated test, the volume order is eventually suitable. -/
def conv1 (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (_T : Hierarchy C) : Prop :=
  ∀ n (_v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
    Filter.Eventually (fun k => C.suitable (order k) t) Filter.atTop

/-- Pointwise-row part: on top of the volume part, each smeared insertion
    has a pointwise row limit. -/
def conv2 (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C) : Prop :=
  conv1 g C order T ∧
  ∀ n (v : Fin n → C.Token) (t : WilsonFamily.SeparatedTest n),
    ∃ row : ℕ → ℂ, ∀ p, C.suitable p t →
      Filter.Tendsto (fun N => C.smear N p v t) Filter.atTop (nhds (row p))

/-- Wilson-convergence leaf 1: obtain a `Hierarchy` whose volume-growth
    part `conv1` holds. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, conv1 g C order T

/-- Wilson-convergence leaf 2: on the volume part, obtain a `T` with the
    pointwise row limits (`conv2`). -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, conv1 g C order T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, conv2 g C order T

/-- Wilson-convergence leaf 3: on the row part, add the endpoint limit to
    the unselected correlation, completing the full Wilson convergence
    (`R4.wilsonField`). -/
def H3 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, conv2 g C order T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, R4.wilsonField g C order T

/-- The three leaves reassemble the R4 Wilson leaf `R4.H1` by pure
    composition. Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → H3 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.R4.H1 := by
  intro h1 h2 h3 g hn hg hreg
  have A1 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, conv1 g C order T :=
    h1 g hn hg hreg
  have A2 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, conv2 g C order T :=
    h2 g hn hg A1
  -- `h3 g hn hg A2` is exactly the R4.H1 target: a `T` with full Wilson
  -- convergence (`R4.wilsonField`).
  exact h3 g hn hg A2

end R5

--
-- 6. The R6 split: the mass-gap leaf R3.H3 into two open pillars.
--

namespace R6

/-- Spectral-vanishing part of the discrete mass gap: below the gap `1/(k+1)`
    the positive energy-momentum projection vanishes. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
        ∃ k : ℕ,
          T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0

/-- Spectral-presence part of the discrete mass gap: at a finite energy `m+1`
    the positive energy-momentum projection is non-zero, completing the full
    target `R3.FullHierarchyTarget g`. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T ∧
      ∃ k : ℕ,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0) →
    R3.FullHierarchyTarget g

/-- The two leaves reassemble the R3 mass-gap leaf `R3.H3` by pure
    composition. Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.R3.H3 := by
  intro h1 h2 g hn hg hProps
  have A1 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
          HasTranslationStressTensor T ∧
        ∃ k : ℕ,
          T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 :=
    h1 g hn hg hProps
  -- `h2 g hn hg A1` is exactly `R3.FullHierarchyTarget g`, the target of
  -- `R3.H3`.
  exact h2 g hn hg A1

end R6

--
-- 7. The R7 split: the field-content leaf R3.H2 into two open pillars.
--

namespace R7

/-- Curvature-field-content pillar: on a `T` with `T.Properties order`, add
    the local gauge-invariant curvature-polynomial field content
    `HasCurvatureFieldContent T`. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧ ∃ T : Hierarchy C, T.Properties order) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T

/-- Translation-stress pillar: on a `T` with `T.Properties order` and the
    curvature-field content, add the local stress tensor that generates
    translations by its Ward identity, `HasTranslationStressTensor T`,
    completing the field-content leaf `R3.H2`. -/
def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    (∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T) →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
      ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
        HasTranslationStressTensor T

/-- The two leaves reassemble the R3 field-content leaf `R3.H2` by pure
    composition. Provable by the kernel; no `sorry`. -/
theorem main : H1 → H2 → OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2.R3.H2 := by
  intro h1 h2 g hn hg hProps
  have A1 : ∃ C : WilsonFamily g, WilsonRegularity C ∧
        ∃ order : ℕ → ℕ, StrictMono order ∧
        ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T :=
    h1 g hn hg hProps
  -- `h2 g hn hg A1` is exactly the `R3.H2` target.
  exact h2 g hn hg A1

end R7

--
-- 8. The `amplitudePositive` closure: one conjunct of the deepest open leaf.
--

--
-- The `amplitudePositive` conjunct of the non-free `TraceTest` (`R4.H4`) is a
-- standard linear-algebra fact: for a simple gauge group the Lie algebra is a
-- non-zero real subspace, so its `finrank` is at least one and the coefficient
-- `3 * finrank / pi^4` is positive. This closes one concrete conjunct of the
-- genuinely open leaf; the remaining conjuncts of `TraceTest` (the centered
-- vacuum trace, the short-distance limit, and the Wick-term exclusion) remain
-- open and are not touched.

/-- A simple gauge group has a non-zero Lie algebra. -/
theorem nontrivial_lie (g : GaugeGroup) (hg : g.IsSimple) : Nontrivial g.lieAlgebra := by
  obtain ⟨X, hx, Y, hy, hcomm⟩ := hg.1
  -- If X were 0, then X*Y - Y*X = 0*Y - Y*0 = 0, contradicting hcomm.
  have hXnz : X ≠ 0 := by
    intro hX0
    have h0 : X * Y - Y * X = 0 := by
      rw [hX0]
      calc
        0 * Y - Y * 0 = 0 * Y - 0 := by rw [mul_zero]
        _ = 0 - 0 := by rw [zero_mul]
        _ = 0 := by rw [sub_self]
    exact hcomm h0
  have hsub : (Subtype.mk X hx : g.lieAlgebra) ≠ 0 := by
    intro h
    rw [Subtype.mk.injEq] at h
    exact hXnz h
  exact ⟨0, Subtype.mk X hx, hsub.symm⟩

/-- The `finrank` of the Lie algebra is positive. -/
example (g : GaugeGroup) (hg : g.IsSimple) : 0 < Module.finrank ℝ g.lieAlgebra := by
  haveI : Nontrivial g.lieAlgebra := nontrivial_lie g hg
  haveI : Module.IsTorsionFree ℝ g.lieAlgebra := by infer_instance
  exact Module.finrank_pos

/-- The `TraceTest` coefficient `3 * finrank(R, lieAlgebra) / pi^4` is positive.
    This is the `amplitudePositive` conjunct of `T.TraceTest`, proved from
    `g.IsSimple` (a standard linear-algebra fact, not the open frontier). -/
theorem amplitudePositive (g : GaugeGroup) (hg : g.IsSimple) :
    0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi ^ 4 := by
  haveI : Nontrivial g.lieAlgebra := nontrivial_lie g hg
  haveI : Module.IsTorsionFree ℝ g.lieAlgebra := by infer_instance
  have hfin : 0 < Module.finrank ℝ g.lieAlgebra := Module.finrank_pos
  have hcast : 0 < (Module.finrank ℝ g.lieAlgebra : ℝ) := Nat.cast_pos.mpr hfin
  have hnum : 0 < 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) := mul_pos (by norm_num) hcast
  have hden : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  exact div_pos hnum hden

--
-- 9. The R8 split: the non-free leaf R4.H4 (T.TraceTest) into its three open conjuncts.
--

namespace R8

variable (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C)

/-
   `T.TraceTest` has four conjuncts. One of them, `amplitudePositive`
   (`0 < 3 * finrank(R, lieAlgebra) / pi^4`), is a standard linear-algebra fact
   already closed above. The other three are genuinely open and are restated
   here as the single target of this leaf. Because the `amplitudePositive`
   conjunct is discharged by the closed `amplitudePositive`, assembling the
   full `T.TraceTest` from the three open conjuncts is a kernel-provable
   conjunction.
-/ 

/-- The three open conjuncts of `T.TraceTest` restated as one proposition:
    `centered` (vacuum-centeredness of the `Field 4` trace), `shortDistance`
    (the OPE short-distance limit), and `excludes` (no Wick-profile
    degeneracy of the two-point trace). -/
def H1 : Prop :=
  (∀ f : TestFunction,
     inner ℂ T.theory.fields.vacuum.1
       (T.theory.fields.field (T.toLabel 4 T.centeredTrace) f T.theory.fields.vacuum).1 = 0) ∧
  Filter.Tendsto (fun r : ℝ => (r^8 * (Real.log r⁻¹)^2) • T.traceTwo r)
    (𝓝[>] 0) (𝓝 ((3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4 : ℝ) : ℂ)) ∧
  (∀ (terms : List (ℂ × Hierarchy.Track)),
     ¬ T.traceTwo =ᶠ[𝓝[>] 0] Hierarchy.wickProfile terms)

/-- The three open conjuncts, together with the closed `amplitudePositive`,
    reassemble the full `T.TraceTest` (the non-free leaf `R4.H4`).
    Provable by the kernel; no `sorry`. -/
theorem main (hg : g.IsSimple) : H1 g C T → T.TraceTest := by
  rintro ⟨hcentered, hshort, hexc⟩
  refine ⟨hcentered, ?_, hshort, hexc⟩
  exact amplitudePositive g hg

end R8

--
-- 10. The R9 split: the OPE leaf R4.H3 (T.OperatorProductExpansion) into its two fields.
--

namespace R9

variable (g : GaugeGroup) (C : WilsonFamily g) (T : Hierarchy C)

/-
   `T.OperatorProductExpansion` is a structure with exactly two fields: the
   OPE `coefficients` bound and the truncated-expansion `remainder` bound.
   Restating them as two propositions and reassembling the structure is a
   kernel-provable conjunction; the two leaves keep the OPE estimate open in
   its two independent parts.
-/ 

/-- The OPE `coefficients` field, restated. -/
def coeffC : Prop :=
  ∀ {I : Type} [Fintype I] (a : I → T.Tag) (M η ε : ℝ),
    0 ≤ M → 0 < η → 0 < ε → ∀ j (i : T.Channel j), ∀ᶠ r : ℝ in 𝓝[>] 0,
    ∀ x o, Hierarchy.Within r M η x o → ‖T.coefficient a j i x o‖ ≤ r ^ ((j:ℝ) - T.weight a - ε)

/-- The OPE `remainder` field, restated. -/
def remC : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (a : I → T.Tag) (b : J → T.Tag)
      (M η c ε : ℝ),
    0 ≤ M → 0 < η → 0 < c → 0 < ε → ∀ D : ℕ,
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x o y, Hierarchy.Within r M η x o → Hierarchy.Clear o y c → ∀ s,
      ‖T.grouped s a x b y -
        ∑ j : Fin (D+1), ∑ i : T.Channel j.val, T.coefficient a j.val i x o *
          T.grouped s (fun _ : Unit => ⟨j.val,T.actor j.val i⟩) (fun _ => o) b y‖
        ≤ r ^ ((D:ℝ) + 1 - T.weight a - ε)

/-- The two restated fields reassemble `T.OperatorProductExpansion` (the OPE
    leaf `R4.H3`). Provable by the kernel; no `sorry`. -/
theorem main : coeffC g C T ∧ remC g C T → T.OperatorProductExpansion := by
  rintro ⟨hc, hr⟩
  exact ⟨hc, hr⟩

end R9

--
-- 11. The OPE `coefficients` leaf: two kernel-closed engines.
--

namespace OPEconsequences

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

/-- Engine:  `r^p -> 0` as `r -> 0+` for `p > 0`.  This is the decay of the OPE
    coefficient bound's right-hand side in the positive-exponent regime
    `(j:ℝ) - weight a - ε > 0`.  Pure Mathlib. -/
theorem rpow_tendsto_zero (p : ℝ) (hp : 0 < p) :
    Filter.Tendsto (fun r : ℝ => r ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h0 : (0 : ℝ) ^ p = 0 := Real.zero_rpow hp.ne'
  have hc : Continuous (fun r : ℝ => r ^ p) :=
    Continuous.rpow continuous_id continuous_const (fun _ => Or.inr hp)
  have hf : Filter.Tendsto (fun r : ℝ => r ^ p) (𝓝 0) (𝓝 0) := by
    simpa [h0] using hc.tendsto 0
  exact hf.mono_left (by
    change 𝓝 (0 : ℝ) ⊓ Filter.principal (Ioi (0 : ℝ)) ≤ 𝓝 (0 : ℝ)
    exact inf_le_left)

/-- Structural: for a multi-insertion OPE operator (two insertion points in `I`)
    in the regime  `η > 2*M`, the coefficient bound's premise
    `Within r M η x o` is *vacuous* for every configuration `x` at every
    positive scale `r`.  The two insertions must lie within `M*r` of the centre
    `o` (triangle: separation `<= 2*M*r`) yet be apart by `η*r`; with
    `η > 2*M` and `r > 0` this is `η*r < 2*M*r` against `η*r <= 2*M*r`
    — impossible.  So the coefficient estimate holds *ex falso* in this regime.
    Pure norm/linear algebra + first-order logic. -/
theorem within_degenerate {I : Type} [Fintype I] (M η : ℝ)
    (h : 2 * M < η) (hd : ∃ i j : I, i ≠ j) :
    ∀ r : ℝ, 0 < r → ∀ (x : I → Spacetime) (o : Spacetime),
      ¬ Hierarchy.Within r M η x o := by
  obtain ⟨i, j, hne⟩ := hd
  intro r hr x o hw
  -- (A) every insertion is within M*r of the centre; (B) distinct ones apart by η*r
  have hsep : η * r ≤ ‖x i - x j‖ := hw.2 i j hne
  have hsum : x i - x j = (x i - o) + (o - x j) := by abel
  have htri : ‖x i - x j‖ ≤ 2 * M * r := by
    calc ‖x i - x j‖ = ‖(x i - o) + (o - x j)‖ := by rw [hsum]
      _ ≤ ‖x i - o‖ + ‖o - x j‖ := norm_add_le _ _
      _ = ‖x i - o‖ + ‖x j - o‖ := by
        rw [show o - x j = -(x j - o) from by abel, norm_neg]
      _ ≤ M * r + M * r := add_le_add (hw.1 i) (hw.1 j)
      _ = 2 * M * r := by ring
  have hcontra : 2 * M * r < η * r := mul_lt_mul_of_pos_right h hr
  have hthis : η * r ≤ 2 * M * r := le_trans hsep htri
  exact lt_irrefl _ (lt_of_lt_of_le hcontra hthis)

end OPEconsequences

--
-- 12. The Wilson `mesh` decay engine:  C.mesh N -> 0 as N -> ∞.
--

namespace WilsonConvergence

variable {g : GaugeGroup} (C : WilsonFamily g)

/-- `C.mesh N -> 0` as `N -> ∞`.  Since `C.denominator : ℕ -> ℕ+` is
    strictly increasing (`denominatorStrict`), the denominator value
    `(C.denominator N).val` tends to `+∞` in `ℕ` (`StrictMono.tendsto_atTop`);
    lifting to `ℝ` and inverting gives
    `C.mesh N = ((C.denominator N).val : ℝ)⁻¹ -> 0`.  Pure natural-number
    monotonicity + the standard `x -> ∞` implies `x⁻¹ -> 0` inversion; no
    analysis beyond that.  This is the key analytic precondition for the Wilson
    `smear` term `C.smear N p v t = (C.mesh N)^(4n) · (...)` to vanish in the
    mesh-direction of the Wilson convergence leaf `R5.H1`. -/
theorem mesh :
    Filter.Tendsto (fun N : ℕ => C.mesh N) Filter.atTop (𝓝 (0 : ℝ)) := by
  -- (1) StrictMono -> atTop: the denominator value tends to +∞ in ℕ.
  have htop := _root_.StrictMono.tendsto_atTop C.denominatorStrict
  -- (2) Lift to ℝ: casting a divergent natural sequence keeps it divergent.
  --     The `show ... : Filter ℝ` pins the instance to ℝ (fixing the meta
  --     that would otherwise leave `Archimedean ?R` unsolved).
  have hcast : Filter.Tendsto (fun N : ℕ => ((C.denominator N).val : ℝ))
      Filter.atTop (Filter.atTop : Filter ℝ) :=
    Filter.Tendsto.comp
      (show Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop (Filter.atTop : Filter ℝ) from
        tendsto_natCast_atTop_atTop)
      htop
  -- (3) Invert: x -> +∞ in ℝ implies x⁻¹ -> 0.
  have hinv : Filter.Tendsto (fun N : ℕ => ((C.denominator N).val : ℝ)⁻¹)
      Filter.atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hcast
  -- (4) By definition, C.mesh N = ((C.denominator N).val : ℝ)⁻¹.
  simpa [WilsonFamily.mesh] using hinv

end WilsonConvergence

--
-- 13. The Wilson `smear` mesh-prefactor:  (C.mesh N : ℂ)^(4n) -> 0 as N -> ∞ (n ≥ 1).
--

namespace WilsonSmear

variable {g : GaugeGroup} (C : WilsonFamily g)

/-- The Wilson `smear` term is
    `C.smear N p v t = (C.mesh N : ℂ)^(4*n) * (finite sum over the lattice)`
    for `n` insertion labels.  For at least one insertion (`n ≥ 1`), the
    *mesh prefactor* `(C.mesh N : ℂ)^(4*n)` tends to `0` as `N -> ∞`:
    `C.mesh N -> 0` in `ℝ` (the closed engine `WilsonConvergence.mesh`),
    the real-to-complex embedding is continuous
    (`Complex.continuous_ofReal`), and the `4n`-th power is continuous
    (`continuous_pow`) with value `0^(4n) = 0` (`zero_pow`, since
    `4n ≠ 0`).  This isolates exactly which part of the smear decay is
    closed: the mesh prefactor.  The lattice sum (and hence whether the
    whole smear converges) remains the open Wilson convergence content. -/
theorem smearPrefactor (n : ℕ) (hn : 0 < n) :
    Filter.Tendsto (fun N : ℕ => (C.mesh N : ℂ) ^ (4 * n)) Filter.atTop (𝓝 (0 : ℂ)) := by
  -- (1) real mesh -> 0 (closed in WilsonConvergence.mesh)
  have hmesh : Filter.Tendsto (fun N : ℕ => C.mesh N) Filter.atTop (𝓝 (0 : ℝ)) :=
    WilsonConvergence.mesh C
  -- (2) the real->complex embedding of the mesh tends to 0 in ℂ
  have hoff : Filter.Tendsto (fun m : ℝ => (m : ℂ)) (𝓝 (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa [Complex.ofReal_zero] using Complex.continuous_ofReal.tendsto (0 : ℝ)
  have h1 : Filter.Tendsto (fun N : ℕ => (C.mesh N : ℂ)) Filter.atTop (𝓝 (0 : ℂ)) :=
    Filter.Tendsto.comp hoff hmesh
  -- (3) the 4n-th power is continuous at 0 and maps 0 to 0
  have h4nne : 4 * n ≠ 0 := by
    have hpos : 0 < 4 * n := by
      apply Nat.mul_pos
      · norm_num
      exact hn
    exact Nat.pos_iff_ne_zero.mp hpos
  have hval : (0 : ℂ) ^ (4 * n) = (0 : ℂ) := zero_pow h4nne
  have hpow : Filter.Tendsto (fun z : ℂ => z ^ (4 * n)) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hval] using (continuous_pow (4 * n)).tendsto (0 : ℂ)
  -- (4) compose:  N ↦ (mesh N : ℂ)^(4n)  tends to 0
  exact Filter.Tendsto.comp hpow h1

end WilsonSmear

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R2
