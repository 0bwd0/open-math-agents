import OMAStatements.S_mo_476235
import Mathlib

/-!
Proof for mo-476235: yes. For every Schauder basis the ordered diagonal sums converge to the
trace, and for unconditional bases the diagonal series has the trace as unconditional sum.

No answer was posted on the source question; a comment by Nandor points to G. L. Litvinov,
On the traces of linear operators in locally convex spaces. The argument is the standard one for
nuclear operators: with `T v = ∑ₖ ⟪y k, v⟫ • x k`, the finite diagonal sum over `A` equals
`∑ₖ ⟪y k, P_A (x k)⟫` where `P_A` is the basis projection; the projections are uniformly bounded
(Banach-Steinhaus, `exists_norm_proj_le` in Mathlib) and converge pointwise to the identity, so
dominated convergence (`tendsto_tsum_of_dominated_convergence`) gives the limit `∑ₖ ⟪y k, x k⟫`.
Applied to the unconditional basis of the Hilbert basis `e`, this limit is the trace.
-/

open scoped InnerProductSpace
open Filter Topology OMA.S_mo_476235

namespace OMA.P_mo_476235

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The finite diagonal sum over `A` as a series in the nuclear representation. -/
theorem hasSum_diag {L : SummationFilter ℕ} (b : GeneralSchauderBasis ℕ ℂ H L)
    (T : H →L[ℂ] H) (x y : ℕ → H) (hT : ∀ v, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v))
    (A : Finset ℕ) :
    HasSum (fun k => ⟪y k, GeneralSchauderBasis.proj b A (x k)⟫_ℂ)
      (∑ n ∈ A, b.coord n (T (b n))) := by
  have h := hasSum_sum (s := A) (f := fun n k => b.coord n (⟪y k, b n⟫_ℂ • x k))
    (a := fun n => b.coord n (T (b n))) (fun n _ => (hT (b n)).mapL (b.coord n))
  convert h using 1
  funext k
  rw [GeneralSchauderBasis.proj_apply, inner_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [inner_smul_right, map_smul, smul_eq_mul, mul_comm]

/-- Dominated convergence along any family of uniformly bounded, pointwise convergent
projections. -/
theorem tendsto_diag {L : SummationFilter ℕ} (b : GeneralSchauderBasis ℕ ℂ H L)
    {α : Type} {F : Filter α} (A : α → Finset ℕ) (C : ℝ)
    (hC : ∀ a, ‖GeneralSchauderBasis.proj b (A a)‖ ≤ C)
    (hA : ∀ v, Tendsto (fun a => GeneralSchauderBasis.proj b (A a) v) F (𝓝 v))
    (T : H →L[ℂ] H) (x y : ℕ → H) (hs : Summable fun k => ‖x k‖ * ‖y k‖)
    (hT : ∀ v, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v)) :
    Tendsto (fun a => ∑ n ∈ A a, b.coord n (T (b n))) F (𝓝 (∑' k, ⟪y k, x k⟫_ℂ)) := by
  have hbd : ∀ a k, ‖⟪y k, GeneralSchauderBasis.proj b (A a) (x k)⟫_ℂ‖ ≤
      C * (‖x k‖ * ‖y k‖) := by
    intro a k
    calc ‖⟪y k, GeneralSchauderBasis.proj b (A a) (x k)⟫_ℂ‖
        ≤ ‖y k‖ * ‖GeneralSchauderBasis.proj b (A a) (x k)‖ := norm_inner_le_norm _ _
      _ ≤ ‖y k‖ * (C * ‖x k‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact ((GeneralSchauderBasis.proj b (A a)).le_opNorm (x k)).trans
            (mul_le_mul_of_nonneg_right (hC a) (norm_nonneg _))
      _ = C * (‖x k‖ * ‖y k‖) := by ring
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := F)
    (f := fun a k => ⟪y k, GeneralSchauderBasis.proj b (A a) (x k)⟫_ℂ)
    (g := fun k => ⟪y k, x k⟫_ℂ) (bound := fun k => C * (‖x k‖ * ‖y k‖))
    (hs.mul_left C) (fun k => tendsto_const_nhds.inner (hA (x k)))
    (Eventually.of_forall hbd)
  refine key.congr fun a => ?_
  exact (hasSum_diag b T x y hT (A a)).tsum_eq

/-- Part (b) with the nuclear limit in place of the trace. -/
theorem hasSum_uncond (b : UnconditionalSchauderBasis ℕ ℂ H) (T : H →L[ℂ] H) (x y : ℕ → H)
    (hs : Summable fun k => ‖x k‖ * ‖y k‖)
    (hT : ∀ v, HasSum (fun k => ⟪y k, v⟫_ℂ • x k) (T v)) :
    HasSum (fun n => b.coord n (T (b n))) (∑' k, ⟪y k, x k⟫_ℂ) := by
  obtain ⟨C, hC⟩ := UnconditionalSchauderBasis.exists_norm_proj_le b
  exact tendsto_diag b (F := (SummationFilter.unconditional ℕ).filter) (fun A => A) C hC
    (GeneralSchauderBasis.tendsto_proj b) T x y hs hT

end OMA.P_mo_476235

open OMA.P_mo_476235

theorem OMA.solution : type_of% @OMA.S_mo_476235.main := by
  intro H _ _ _ e T hT
  obtain ⟨x, y, hs, hTv⟩ := hT
  have htr : OMA.S_mo_476235.hilbertTrace e T = ∑' k, ⟪y k, x k⟫_ℂ := by
    have h1 := hasSum_uncond e.toUnconditionalSchauderBasis T x y hs hTv
    have h3 : HasSum (fun n => ⟪e n, T (e n)⟫_ℂ) (∑' k, ⟪y k, x k⟫_ℂ) := by
      convert h1 using 1
      funext n
      simp [innerSL_apply_apply]
    exact h3.tsum_eq
  rw [htr]
  refine ⟨fun b => ?_, fun b => hasSum_uncond b T x y hs hTv⟩
  obtain ⟨C, hC⟩ := SchauderBasis.exists_norm_proj_le b
  exact tendsto_diag b (F := atTop) (fun N => Finset.range N) C hC
    (SchauderBasis.tendsto_proj b) T x y hs hTv
