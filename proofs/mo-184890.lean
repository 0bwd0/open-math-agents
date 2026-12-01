import OMAStatements.S_mo_184890
import Mathlib
open MeasureTheory Set OMA.S_mo_184890
private theorem mass : μ Set.univ = 1 := by simp [μ, Real.volume_Ioc]
private theorem pcont {g : ℝ → ℝ} (h : Integrable g μ) : Continuous (prim g) := by
  letI : NullSingletonClass μ := by unfold μ; infer_instance
  unfold prim
  exact intervalIntegral.continuous_primitive (fun a b => h.intervalIntegrable) 0
private theorem pint {g : ℝ → ℝ} (h : Integrable g μ) : Integrable (prim g) μ := by
  change IntegrableOn _ (Ioc 0 1) volume
  exact (pcont h).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
private theorem lint {m} (v : Scalar m) (k : ℕ) : Integrable (level v k) μ := by
  induction k with
  | zero => exact (Lp.memLp v.ofLp.2).integrable (by norm_num)
  | succ k ih => exact ((pint ih).add (integrable_const _)).sub (integrable_const _)
private theorem mean {m} (v : Scalar m) (k : Fin m) : (∫ x, level v (k.val+1) x ∂μ) = v.ofLp.1 k := by
  simp only [level, dif_pos k.isLt]
  have h : Integrable (fun x => prim (level v k) x + v.ofLp.1 k) μ := (pint (lint v k)).add (integrable_const _)
  rw [integral_sub h (integrable_const (∫ t, prim (level v k) t ∂μ)), integral_add (pint (lint v k)) (integrable_const (v.ofLp.1 k))]
  simp [integral_const, measureReal_def, mass]
private theorem prim_congr {f g : ℝ → ℝ} (h : f =ᵐ[μ] g) : prim f = prim g := by
  funext x
  exact intervalIntegral.integral_congr_ae (h.mono fun t ht _ => ht)
private theorem inside : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 :=
  (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ hx => Ioc_subset_Icc_self hx
theorem OMA.solution : type_of% @OMA.S_mo_184890.main := by
  classical
  intro m n hm hn
  refine ⟨?_, ?_, ?_⟩
  · intro v
    refine ⟨?_, fun j k => mean (v j) k⟩
    intro j
    refine ⟨Lp.memLp _, ?_⟩
    intro k hk x hx
    simp [level, prim]; ring
  · intro u hu
    let v : W m n := WithLp.toLp 2 (fun j => WithLp.toLp 2 ((WithLp.toLp 2 (fun k : Fin m => ∫ x, u j (k.val+1) x ∂μ)), (hu j).1.toLp (u j 0)))
    refine ⟨v, fun j => ?_⟩
    have h0 : u j 0 =ᵐ[μ] level (v j) 0 := (MemLp.coeFn_toLp (hu j).1).symm
    refine ⟨h0, ?_⟩
    have step (k : ℕ) (hk : k < m) (ha : u j k =ᵐ[μ] level (v j) k) : EqOn (u j (k+1)) (level (v j) (k+1)) (Icc 0 1) := by
      have he (x) (hx : x ∈ Icc (0:ℝ) 1) := (hu j).2 k hk x hx
      have hav : (∫ t, u j (k+1) t ∂μ) = u j (k+1) 0 + ∫ t, prim (level (v j) k) t ∂μ := by
        calc
          _ = ∫ t, (u j (k+1) 0 + prim (level (v j) k) t) ∂μ := integral_congr_ae (inside.mono fun t ht => (he t ht).trans (by rw [prim_congr ha]))
          _ = _ := by rw [integral_add (integrable_const _) (pint (lint _ _))]; simp [measureReal_def, mass]
      intro x hx
      rw [he x hx, prim_congr ha, level, dif_pos hk]
      change _ = _ + (∫ t, u j (k+1) t ∂μ) - _
      rw [hav]; ring
    intro k
    induction k with
    | zero => intro hk; exact step 0 hk h0
    | succ k ih => intro hk; exact step _ hk (inside.mono fun t ht => ih (by omega) ht)
  · obtain ⟨s,b,h⟩ := exists_hilbertBasis ℝ (W m n)
    refine ⟨s,b,fun v => ?_⟩
    simpa only [real_inner_comm v (b _), ← pow_two, real_inner_self_eq_norm_sq] using b.hasSum_inner_mul_inner v v
