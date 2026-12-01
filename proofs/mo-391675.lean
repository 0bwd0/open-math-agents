import OMAStatements.S_mo_391675
import Mathlib
open OMA.S_mo_391675 Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_391675.main := by
  intro X B _ _ _ _ _ _ _ J _ _ T hT hlim hs
  have ha (L : StrongDual ℝ B) (n : ℕ) : Atomic J (L.comp (T n)) := by
    obtain ⟨k,x,v,h⟩ := hs n
    refine ⟨k,x,fun i => L (v i),fun f => ?_⟩
    simp [ContinuousLinearMap.comp_apply, h, map_sum, mul_comm]
  have hb (L : StrongDual ℝ B) (n : ℕ) : ‖L.comp (T n)‖ ≤ ‖L‖ := by
    exact (L.opNorm_comp_le _).trans (by simpa using mul_le_mul_of_nonneg_left (hT n) (norm_nonneg L))
  constructor
  · intro L
    refine ⟨fun n => L.comp (T n), fun n => ⟨ha L n, hb L n⟩, ?_⟩
    apply (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ B) (by intro a b h; ext f; exact DFunLike.congr_fun h f)).2
    intro f
    exact (L.continuous.tendsto f).comp (hlim f)
  · intro f
    constructor
    · rintro r ⟨L,_,hn,rfl⟩
      exact (le_abs_self _).trans ((L.le_opNorm f).trans (by simpa using mul_le_mul_of_nonneg_right hn (norm_nonneg f)))
    · intro b h
      obtain ⟨L,hn,hf⟩ := exists_dual_vector' ℝ f
      change L f = ‖f‖ at hf
      rw [← hf]
      apply le_of_tendsto ((L.continuous.tendsto f).comp (hlim f))
      exact Eventually.of_forall (fun n => h ⟨L.comp (T n), ha L n, (hb L n).trans hn.le, rfl⟩)
