import OMAStatements.S_mo_95156
import Mathlib
open OMA.S_mo_95156 Filter
open scoped Topology NNReal

theorem OMA.solution : type_of% @OMA.S_mo_95156.main := by
  intro P Q A B _ _ h z ha hb
  obtain ⟨i,r,k,hi,hr,hk,hres,hT⟩ := h z ha hb
  let S := Metric.closedBall z r
  have hz : z ∈ S := Metric.mem_closedBall_self hr.le
  let c : S := ⟨z,hz⟩
  letI : Nonempty S := ⟨c⟩
  haveI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let T (n : ℕ) := step (P (i n)) (Q (i n))
  let f (n : ℕ) : S → S := fun x => ⟨T n x,(hT n).1 x.property⟩
  have hf (n : ℕ) : ContractingWith k (f n) :=
    ⟨hk, fun x y => (hT n).2 x.property y.property⟩
  let u (n : ℕ) := (hf n).fixedPoint (f n)
  refine ⟨i,fun n => (u n : Plane),hi,?_,?_⟩
  · intro n
    have he : T n (u n) = (u n : Plane) := congrArg Subtype.val (hf n).fixedPoint_isFixedPt
    change (u n : Plane) - (_,_) = (u n : Plane) at he
    have h0 := sub_eq_self.mp he
    exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  · have ht : Tendsto (fun n => T n z) atTop (𝓝 z) := by
      simpa [T,step] using (tendsto_const_nhds (x := z)).sub hres
    have hd := (tendsto_const_nhds (x := z)).dist ht
    have hlim : Tendsto (fun n => dist z (T n z) / (1 - (k : ℝ))) atTop (𝓝 0) := by
      simpa using hd.div_const (1 - (k : ℝ))
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) _ hlim
    intro n
    rw [dist_comm]
    exact (hf n).dist_fixedPoint_le c
