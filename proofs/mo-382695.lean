import OMAStatements.S_mo_382695
import Mathlib
open OMA.S_mo_382695 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_382695.main := by
  intro s hs a ha ha1 r P hB hp hrow
  obtain ⟨B,hB⟩ := hB
  let F := horizon a r P
  have step (t : ℕ) (i : Fin s) (x y : Fin s → ℝ) (D : ℝ) (h : ∀ j, |x j - y j| ≤ D) :
      |(r t i + a * ∑ j, P t i j * x j) - (r t i + a * ∑ j, P t i j * y j)| ≤ a * D := by
    rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg ha]
    apply mul_le_mul_of_nonneg_left _ ha
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, P t i j * D := Finset.sum_le_sum fun j _ => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp t i j)]
        exact mul_le_mul_of_nonneg_left (h j) (hp t i j)
      _ = D := by rw [← Finset.sum_mul, hrow, one_mul]
  have inc (n t : ℕ) (i : Fin s) : |F 0 (n+1) t i - F 0 n t i| ≤ a^n * B := by
    induction n generalizing t i with
    | zero => simpa [F,horizon] using hB t i
    | succ n ih =>
      calc
        _ ≤ a * (a^n * B) := step t i _ _ _ (fun j => ih (t+1) j)
        _ = _ := by ring
  let V : ℕ → Fin s → ℝ := fun t i => ∑' n : ℕ, (F 0 (n+1) t i - F 0 n t i)
  have conv (t : ℕ) (i : Fin s) : Tendsto (fun n => F 0 n t i) atTop (𝓝 (V t i)) := by
    have summ := ((summable_geometric_of_lt_one ha ha1).mul_right B).of_norm_bounded
      (fun n => (Real.norm_eq_abs _).symm ▸ inc n t i)
    have e (n : ℕ) : ∑ k ∈ Finset.range n, (F 0 (k+1) t i - F 0 k t i) = F 0 n t i := by
      induction n with
      | zero => simp [F,horizon]
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    simpa only [e] using summ.hasSum.tendsto_sum_nat
  refine ⟨V, ?_, ?_⟩
  · intro t v
    apply tendsto_pi_nhds.mpr
    intro i
    let C := ∑ j, |v j|
    have diff (n t : ℕ) (i : Fin s) : |F v n t i - F 0 n t i| ≤ a^n * C := by
      induction n generalizing t i with
      | zero =>
        simpa [F,horizon,C] using (Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
      | succ n ih =>
        calc
          _ ≤ a * (a^n * C) := step t i _ _ _ (fun j => ih (t+1) j)
          _ = _ := by ring
    have h0 : Tendsto (fun n => F v n t i - F 0 n t i) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun n => a^n * C) (fun n => by simpa only [Real.norm_eq_abs] using diff n t i) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha ha1).mul_const C)
    simpa using h0.add (conv t i)
  · intro t i
    apply tendsto_nhds_unique ((conv t i).comp (tendsto_add_atTop_nat 1))
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_finsetSum _ fun j _ => tendsto_const_nhds.mul (conv (t+1) j)))
