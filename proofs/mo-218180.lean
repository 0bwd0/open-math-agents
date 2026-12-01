import OMAStatements.S_mo_218180
import Mathlib
open OMA.S_mo_218180
namespace CornerBound
noncomputable def cost {n : ℕ} (v : Vertex n) (x : Point n) (i : Fin n) : ℝ := 1 - corner v i * x i
noncomputable def cap {n : ℕ} (v : Vertex n) (x : Point n) : ℝ := max 0 (1 - ∑ i, cost v x i)
noncomputable def total {n : ℕ} (s : Finset (Vertex n)) (x : Point n) : ℝ := ∑ v ∈ s, cap v x
private lemma capConv {n : ℕ} (v : Vertex n) : ConvexOn ℝ (box n) (cap v) := by
  have hc : Convex ℝ (box n) := convex_Icc _ _
  apply (convexOn_const (0:ℝ) hc).sup
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  change 1 - ∑ i, cost v (a • x + b • y) i ≤ a * (1 - ∑ i, cost v x i) + b * (1 - ∑ i, cost v y i)
  have eqn (i : Fin n) : cost v (a • x + b • y) i = a * cost v x i + b * cost v y i := by
    simp only [cost, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -hab
  simp_rw [eqn]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; linarith
private lemma totalConv {n : ℕ} (s : Finset (Vertex n)) : ConvexOn ℝ (box n) (total s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : total (∅ : Finset (Vertex n)) = fun _ => 0 := by funext x; simp [total]
    rw [h]; exact convexOn_const _ (convex_Icc _ _)
  | insert v s hv ih =>
    have h : total (insert v s) = cap v + total s := by funext x; simp [total, hv]
    rw [h]; exact (capConv v).add ih
noncomputable def signV {n : ℕ} (x : Point n) : Vertex n := fun i => decide (0 ≤ x i)
private lemma capZero {n : ℕ} (v : Vertex n) (x : box n) (h : v ≠ signV x.val) : cap v x = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have nonneg (j : Fin n) : 0 ≤ cost v x j := by
    have hl : -1 ≤ x.val j := x.property.1 j
    have hr : x.val j ≤ 1 := x.property.2 j
    cases hh : v j <;> simp [cost, corner, hh] <;> linarith
  have big : 1 ≤ cost v x i := by
    cases hh : v i <;> simp_all [cost, corner, signV] <;> linarith
  have hs := Finset.single_le_sum (s := Finset.univ) (f := cost v x) (fun j _ => nonneg j) (Finset.mem_univ i)
  exact max_eq_left (by linarith)
private def cornerBox {n : ℕ} (v : Vertex n) : box n := ⟨corner v, by
  constructor <;> intro i <;> cases h : v i <;> norm_num [corner,h]⟩
private lemma atVertex {n : ℕ} (s : Finset (Vertex n)) (v : Vertex n) : total s (corner v) = if v ∈ s then 1 else 0 := by
  classical
  have hh : signV (corner v) = v := by funext i; cases h : v i <;> norm_num [signV,corner,h]
  have hv : cap v (corner v) = 1 := by
    have z (i : Fin n) : cost v (corner v) i = 0 := by cases h : v i <;> norm_num [cost,corner,h]
    simp [cap,z]
  have oth (w : Vertex n) (hw : w ≠ v) : cap w (corner v) = 0 := capZero w (cornerBox v) (by simpa [cornerBox,hh] using hw)
  unfold total
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem v h (fun w _ hw => oth w hw), hv]
  · exact Finset.sum_eq_zero fun w hw => oth w (fun he => h (he ▸ hw))
private lemma traceSet {n k : ℕ} (t : Tree n k) (base : Point n → ℝ) : ∃ s : Finset (Vertex n), s.card ≤ k + 1 ∧ run t base ∈ s ∧ ∀ g : Point n → ℝ, (∀ x : box n, signV x.val ∈ s → g x = base x) → run t g = run t base := by
  classical
  induction t with
  | output v => exact ⟨{v}, by simp, by simp [run], by simp [run]⟩
  | query x next ih =>
    obtain ⟨s, hs, hv, hg⟩ := ih (base x)
    refine ⟨insert (signV x.val) s, (Finset.card_insert_le ..).trans (by omega), Finset.mem_insert_of_mem hv, ?_⟩
    intro g h; simp only [run, h x (Finset.mem_insert_self ..)]
    exact hg g (fun y hy => h y (Finset.mem_insert_of_mem hy))
end CornerBound
open CornerBound
theorem OMA.solution : type_of% @OMA.S_mo_218180.main := by
  classical
  intro n k hn hk t
  obtain ⟨s, hs, hout, hrun⟩ := traceSet t (total Finset.univ)
  have ltcard : s.card < (Finset.univ : Finset (Vertex n)).card := by simpa [Vertex] using hs.trans_lt hk
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card ltcard
  let u := (Finset.univ : Finset (Vertex n)).erase w
  have same : run t (total u) = run t (total Finset.univ) := by
    apply hrun; intro x hx
    have hz := capZero w x (fun eq => hw (eq ▸ hx))
    simpa [total,u,hz] using Finset.sum_erase_add (s := (Finset.univ : Finset (Vertex n))) (fun v => cap v x) (Finset.mem_univ w)
  refine ⟨total u, ?_, totalConv u, ⟨w, by simp [atVertex,u]⟩, ?_⟩
  · unfold total cap cost; fun_prop
  · have hne : run t (total Finset.univ) ≠ w := fun h => hw (h ▸ hout)
    simp [same, atVertex,u,hne]
