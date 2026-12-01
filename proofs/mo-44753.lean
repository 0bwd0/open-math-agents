import OMAStatements.S_mo_44753
import Mathlib
open Filter
open scoped Topology
namespace OMA.S_mo_44753
private theorem sound {p e x u} (h : Eval p e x u) :
    ((∀ᶠ z in 𝓝[≠] 0, Defined e z) ∧ Tendsto (val e) (𝓝[≠] 0) (𝓝 x)) ∧
    (p = false → val e 0 = x ∧ HasDerivAt (val e) u 0) := by
  induction h with
  | var => exact ⟨⟨Eventually.of_forall (fun _ => trivial), tendsto_id.mono_left nhdsWithin_le_nhds⟩, fun _ => ⟨rfl, hasDerivAt_id _⟩⟩
  | lit => exact ⟨⟨Eventually.of_forall (fun _ => trivial), tendsto_const_nhds⟩, fun _ => ⟨rfl, hasDerivAt_const _ _⟩⟩
  | add _ _ A B =>
    refine ⟨⟨A.1.1.and B.1.1, A.1.2.add B.1.2⟩, fun k => ?_⟩
    exact ⟨congrArg₂ (·+·) (A.2 k).1 (B.2 k).1, (A.2 k).2.add (B.2 k).2⟩
  | neg _ A =>
    exact ⟨⟨A.1.1, A.1.2.neg⟩, fun k => ⟨congrArg Neg.neg (A.2 k).1, (A.2 k).2.neg⟩⟩
  | mul _ _ A B =>
    refine ⟨⟨A.1.1.and B.1.1, A.1.2.mul B.1.2⟩, fun k => ⟨congrArg₂ (·*·) (A.2 k).1 (B.2 k).1, ?_⟩⟩
    simpa only [(A.2 k).1, (B.2 k).1, val] using (A.2 k).2.mul (B.2 k).2
  | quot _ _ hy A B =>
    refine ⟨⟨A.1.1.and (B.1.1.and (B.1.2.eventually_ne hy)), A.1.2.div B.1.2 hy⟩, fun k => ⟨congrArg₂ (·/·) (A.2 k).1 (B.2 k).1, ?_⟩⟩
    simpa only [(A.2 k).1, (B.2 k).1, val] using (A.2 k).2.div (B.2 k).2 ((B.2 k).1 ▸ hy)
  | exp _ A =>
    refine ⟨⟨A.1.1, A.1.2.cexp⟩, fun k => ⟨congrArg Complex.exp (A.2 k).1, ?_⟩⟩
    simpa only [val, (A.2 k).1] using (A.2 k).2.cexp
  | log _ hx A =>
    refine ⟨⟨A.1.1.and (A.1.2 (Complex.isOpen_slitPlane.mem_nhds hx)), A.1.2.clog hx⟩, fun k => ⟨congrArg Complex.log (A.2 k).1, ?_⟩⟩
    simpa only [val, (A.2 k).1] using (A.2 k).2.clog ((A.2 k).1 ▸ hx)
  | @cancel a b u v _ _ hv A B =>
    obtain ⟨ha, da⟩ := A.2 rfl
    obtain ⟨hb, db⟩ := B.2 rfl
    have sa : Tendsto (fun z => val a z / z) (𝓝[≠] 0) (𝓝 u) := by
      simpa [ha, smul_eq_mul, div_eq_inv_mul] using da.tendsto_slope_zero
    have sb : Tendsto (fun z => val b z / z) (𝓝[≠] 0) (𝓝 v) := by
      simpa [hb, smul_eq_mul, div_eq_inv_mul] using db.tendsto_slope_zero
    have nz : ∀ᶠ z in 𝓝[≠] 0, val b z ≠ 0 := (sb.eventually_ne hv).mono fun z h hz => h (by simp [hz])
    refine ⟨⟨A.1.1.and (B.1.1.and nz), (sa.div sb hv).congr' ?_⟩, by simp⟩
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ)] with z hz
    change z ≠ 0 at hz
    exact div_div_div_cancel_right₀ hz (val a z) (val b z)
end OMA.S_mo_44753
open OMA.S_mo_44753
theorem OMA.solution : type_of% @OMA.S_mo_44753.main := by
  intro e x u h
  exact (sound h).1
