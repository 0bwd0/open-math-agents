import OMAStatements.S_mo_497485
import Mathlib
open OMA.S_mo_497485
open scoped BoundedContinuousFunction NNReal
private noncomputable def pack {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    (f : X → E) (hc : Continuous f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) : X →ᵇ E :=
  BoundedContinuousFunction.mkOfBound ⟨f,hc⟩ (C+C) fun x y => (dist_le_norm_add_norm ..).trans (add_le_add (hb x) (hb y))

theorem OMA.solution : type_of% @OMA.S_mo_497485.main := by
 intro S U _ _ _ _ _ _ a b q L ha hb hsmall ψ h hz hψ hM hc hB hcomm
 obtain ⟨M,hM⟩ := hM
 obtain ⟨B,hB⟩ := hB
 let A := a.prodCongr b
 change ∀ x, h (A x + ψ x) = A (h x) at hcomm
 have hqr : (q : ℝ) < 1 := NNReal.coe_lt_one.mpr (lt_of_le_of_lt (by simp : q ≤ q+L) hsmall)
 have hψc := hψ.continuous
 have an (s : S) : ‖a s‖ ≤ q * ‖s‖ := by simpa using ha.norm_sub_le s 0
 have bn (s : U) : ‖b.symm s‖ ≤ q * ‖s‖ := by simpa using hb.norm_sub_le s 0
 let raw (u : (S × U) →ᵇ (S × U)) (x : S × U) : S × U :=
   (a (u (A.symm x)).1 + (ψ (A.symm x + u (A.symm x))).1,
    b.symm ((u (A x)).2 - (ψ (x + u x)).2))
 have bound (u : (S × U) →ᵇ (S × U)) (x : S × U) : ‖raw u x‖ ≤ q * ‖u‖ + M := by
   apply max_le
   · exact (norm_add_le ..).trans (add_le_add ((an _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (u.norm_coe_le_norm _)) q.coe_nonneg)) ((norm_fst_le _).trans (hM _)))
   · calc
       _ ≤ (q : ℝ) * (‖u‖ + M) := (bn _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add ((norm_snd_le _).trans (u.norm_coe_le_norm _)) ((norm_snd_le _).trans (hM _)))) q.coe_nonneg)
       _ ≤ _ := by rw [mul_add]; gcongr; exact mul_le_of_le_one_left ((norm_nonneg _).trans (hM 0)) hqr.le
 let T (u : (S × U) →ᵇ (S × U)) := pack (raw u) (by dsimp [raw]; fun_prop) _ (bound u)
 have ht : ContractingWith (q+L) T := by
   refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun u v => (BoundedContinuousFunction.dist_le (mul_nonneg (q+L).coe_nonneg dist_nonneg)).2 fun x => ?_⟩
   have d (y : S × U) := BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) y
   have dp (y : S × U) : dist (ψ (y + u y)) (ψ (y + v y)) ≤ L * dist u v := by
     simpa only [dist_add_left] using (hψ.dist_le_mul (y + u y) (y + v y)).trans (mul_le_mul_of_nonneg_left (by simpa using d y) L.coe_nonneg)
   change dist (raw u x) (raw v x) ≤ _
   rw [Prod.dist_eq, NNReal.coe_add, add_mul]
   apply max_le
   · apply (dist_add_add_le ..).trans
     apply add_le_add
     · exact (ha.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (d (A.symm x))) q.coe_nonneg)
     · exact (le_max_left ..).trans (dp _)
   · calc
       _ ≤ (q : ℝ) * (dist u v + L * dist u v) := (hb.dist_le_mul ..).trans (mul_le_mul_of_nonneg_left ((dist_sub_sub_le ..).trans (add_le_add ((le_max_right ..).trans (d (A x))) ((le_max_right ..).trans (dp x)))) q.coe_nonneg)
       _ ≤ _ := by
         rw [mul_add]
         exact add_le_add le_rfl (mul_le_of_le_one_left (mul_nonneg L.coe_nonneg dist_nonneg) hqr.le)
 let u := ht.fixedPoint T
 have hu (x) : raw u x = u x := congrArg (fun v : (S × U) →ᵇ (S × U) => v x) ht.fixedPoint_isFixedPt
 let g (x : S × U) := x + u x
 have hg (x) : g (A x) = A (g x) + ψ (g x) := by
   have hs := congrArg Prod.fst (hu (A x))
   have hv := congrArg (fun y : S × U => b y.2) (hu x)
   change a (u (A.symm (A x))).1 + (ψ (A.symm (A x) + u (A.symm (A x)))).1 = (u (A x)).1 at hs
   simp only [ContinuousLinearEquiv.symm_apply_apply] at hs
   change b (b.symm _) = b (u x).2 at hv
   rw [b.apply_symm_apply] at hv
   apply Prod.ext
   · change a x.1 + (u (A x)).1 = a (x.1 + (u x).1) + (ψ (g x)).1
     rw [← hs, map_add, add_assoc]
   · change b x.2 + (u (A x)).2 = b (x.2 + (u x).2) + (ψ (g x)).2
     rw [map_add, ← hv]
     abel
 let w := pack (fun x => h (g x) - x) (by dsimp [g]; fun_prop) (B + ‖u‖) (by
   intro x
   calc
    _ = ‖(h (g x) - g x) + u x‖ := by dsimp [g]; congr 1; abel
    _ ≤ _ := (norm_add_le ..).trans (add_le_add (hB _) (u.norm_coe_le_norm _)))
 have hw (x) : w (A x) = A (w x) := by
   change h (g (A x)) - A x = A (h (g x) - x)
   rw [hg, hcomm, map_sub]
 have wn : ‖w‖ ≤ q * ‖w‖ := by
   apply (BoundedContinuousFunction.norm_le (mul_nonneg q.coe_nonneg (norm_nonneg w))).2
   intro x
   apply max_le
   · have hs := congrArg Prod.fst (hw (A.symm x))
     rw [A.apply_symm_apply] at hs
     exact hs ▸ (an _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans (w.norm_coe_le_norm _)) q.coe_nonneg)
   · have hv := congrArg (fun y : S × U => b.symm y.2) (hw x)
     change b.symm (w (A x)).2 = b.symm (b (w x).2) at hv
     rw [b.symm_apply_apply] at hv
     rw [← hv]
     exact (bn _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans (w.norm_coe_le_norm _)) q.coe_nonneg)
 have wz : w = 0 := by
   apply norm_eq_zero.mp
   nlinarith [norm_nonneg w]
 intro x
 exact ⟨g x, sub_eq_zero.mp (congrArg (fun v : (S × U) →ᵇ (S × U) => v x) wz)⟩
