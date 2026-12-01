import OMAStatements.S_mo_57813
import Mathlib
open Set Filter Topology OMA.S_mo_57813
private def U : Set E := {f | (∀ x, f x ∈ Icc (0:ℝ) 1) ∧ ∃ x, 0 < f x}
private noncomputable def g (t x : ℝ) : ℝ := if t = x then 1 else 0
private theorem cc : CountablyConvex U := by
  intro c f hc hsum hf
  let y : E := fun x => ∑' n, c n * f n x
  have hn (x : ℝ) (n : ℕ) : 0 ≤ c n * f n x := mul_nonneg (hc n) ((hf n).1 x).1
  have hb (x : ℝ) (n : ℕ) : c n * f n x ≤ c n := mul_le_of_le_one_right (hc n) ((hf n).1 x).2
  have hs (x : ℝ) : Summable (fun n => c n * f n x) := Summable.of_nonneg_of_le (hn x) (hb x) hsum.summable
  refine ⟨y, ⟨fun x => ⟨tsum_nonneg (hn x), hasSum_le (hb x) (hs x).hasSum hsum⟩, ?_⟩, Pi.hasSum.mpr (fun x => (hs x).hasSum)⟩
  have he : ∃ n, 0 < c n := by
    by_contra! h
    have hz : c = 0 := funext fun n => le_antisymm (h n) (hc n)
    rw [hz] at hsum
    have hh := hsum.unique (hasSum_zero (α := ℝ) (β := ℕ))
    norm_num at hh
  obtain ⟨n, hn'⟩ := he
  obtain ⟨x,hx⟩ := (hf n).2
  exact ⟨x, (hs x).tsum_pos (hn x) n (mul_pos hn' hx)⟩
private theorem small (d : ℝ) (hd : 0 < d) (k : ℕ) (t s : ℕ → ℝ)
    (h : ∀ i < k, t i ≤ s i ∧ s i ≤ t (i+1) ∧ t (i+1) - t i < d) (x : ℝ) :
    |(∑ i ∈ Finset.range k, (t (i+1) - t i) • g (s i)) x| ≤ 2*d := by
  let p : ℝ → ℝ := fun a => min (x+d) (max (x-d) a)
  have hm : Monotone p := fun a b hab => min_le_min_left _ (max_le_max_left _ hab)
  have hl (i : ℕ) (hi : i < k) : (t (i+1)-t i) * g (s i) x ≤ p (t (i+1)) - p (t i) := by
    obtain ⟨ha,hb,hc⟩ := h i hi
    by_cases hh : s i = x
    · rw [hh] at ha hb
      simp only [g, if_pos hh, mul_one, p]
      rw [max_eq_right (by linarith : x-d ≤ t (i+1)), max_eq_right (by linarith : x-d ≤ t i), min_eq_right (by linarith : t (i+1) ≤ x+d), min_eq_right (by linarith : t i ≤ x+d)]
    · simp only [g, if_neg hh, mul_zero]
      exact sub_nonneg.mpr (hm (ha.trans hb))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [abs_of_nonneg (Finset.sum_nonneg (fun i hi => mul_nonneg (sub_nonneg.mpr ((h i (Finset.mem_range.mp hi)).1.trans (h i (Finset.mem_range.mp hi)).2.1)) (by unfold g; split <;> norm_num)))]
  calc
    _ ≤ ∑ i ∈ Finset.range k, (p (t (i+1)) - p (t i)) := Finset.sum_le_sum (fun i hi => hl i (Finset.mem_range.mp hi))
    _ = _ := Finset.sum_range_sub (fun i => p (t i)) k
    _ ≤ 2*d := by
      have h1 : p (t k) ≤ x+d := min_le_left _ _
      have h2 : x-d ≤ p (t 0) := le_min (by linarith) (le_max_left _ _)
      linarith
private theorem ri : HasRiemann g 0 := by
  intro V hV
  rw [nhds_pi] at hV
  change V ∈ Filter.pi (fun _ : ℝ => 𝓝 (0:ℝ)) at hV
  obtain ⟨⟨I,b⟩, ⟨_, hb⟩, hsub⟩ := Metric.nhds_basis_ball.pi_self.mem_iff.mp hV
  refine ⟨b/4, by positivity, fun k t s _ _ h => hsub ?_⟩
  intro x _
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have := small (b/4) (by positivity) k t s h x
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_57813.main := by
  refine ⟨U, g, cc, fun x _ => ⟨fun t => ?_, ⟨x, by simp [g]⟩⟩, ri, ?_⟩
  · unfold g; split <;> norm_num
  · intro h
    obtain ⟨x,hx⟩ := h.2
    simp at hx
