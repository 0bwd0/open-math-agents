import OMAStatements.S_mo_208019
import Mathlib

open OMA.S_mo_208019

private theorem thresh {n : ℕ} (x : Fin (n+1) → ℝ) (e : ℝ) (he : 0 < e) :
    ∃ t, Threshold x e t ∧ t ∈ Set.Icc (top x + 1/e) (top x + ((n:ℝ)+1)/e) := by
  let a := top x + 1/e
  let b := top x + ((n:ℝ)+1)/e
  have hx (i) : x i ≤ top x := Finset.le_sup' x (Finset.mem_univ i)
  have ha : top x < a := by dsimp [a]; linarith [one_div_pos.mpr he]
  have hab : a ≤ b := by dsimp [a,b]; gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp (s : ℝ) (hs : a ≤ s) (i) : 0 < s - x i := by linarith [hx i]
  have hc : ContinuousOn (cauchy x) (Set.Icc a b) := by
    unfold cauchy
    apply continuousOn_finsetSum
    intro i hi
    exact continuousOn_const.div (continuousOn_id.sub continuousOn_const) (fun s hs => (hp s hs.1 i).ne')
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty x
  change top x = x j at hj
  have hlow : e ≤ cauchy x a := by
    calc
      e = 1/(a - x j) := by dsimp [a]; rw [← hj]; field_simp <;> ring
      _ ≤ _ := Finset.single_le_sum (f := fun i => 1/(a - x i)) (fun i _ => (one_div_pos.mpr (hp a le_rfl i)).le) (Finset.mem_univ j)
  have hhi : cauchy x b ≤ e := by
    have hn : 0 < (n:ℝ)+1 := by positivity
    calc
      cauchy x b ≤ ∑ _i : Fin (n+1), 1/(((n:ℝ)+1)/e) := by
        apply Finset.sum_le_sum
        intro i _
        apply one_div_le_one_div_of_le (div_pos hn he)
        dsimp [b]; linarith [hx i]
      _ = e := by simp <;> field_simp <;> ring
  obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' hab hc (show e ∈ Set.Icc (cauchy x b) (cauchy x a) from ⟨hhi,hlow⟩)
  refine ⟨t, ⟨ha.trans_le ht.1, hte, ?_⟩, ht⟩
  intro s hs
  rw [← hte]
  apply Finset.sum_le_sum
  intro i _
  exact one_div_le_one_div_of_le (hp t ht.1 i) (by linarith)

theorem OMA.solution : type_of% @OMA.S_mo_208019.main := by
  intro n A hA v hB e he
  dsimp only
  obtain ⟨t, ht, htl, htu⟩ := thresh hA.eigenvalues e he
  obtain ⟨u, hu, hul, huu⟩ := thresh hB.eigenvalues e he
  refine ⟨t,u,ht,hu,abs_sub_le_iff.mpr ⟨?_,?_⟩⟩ <;> rw [add_div] at htu huu <;> linarith
