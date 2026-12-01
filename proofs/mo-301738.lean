import OMAStatements.S_mo_301738
import Mathlib

open OMA.S_mo_301738 Filter Topology

private def a : Fin 3 → ℝ := ![2, 0, 0]
private noncomputable def F (c : Fin 3 → ℝ) (i : Fin 3) :=
  a i + c i / (c (i+1) + c (i+2))

private theorem idx (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by
  fin_cases i <;> decide
private theorem others (i j : Fin 3) (h : i ≠ j) : j = i+1 ∨ j = i+2 := by
  fin_cases i <;> fin_cases j <;> first | decide | exact (h rfl).elim

private theorem dOff (a u v z : ℝ) (hp : 0 < z + v) :
    HasDerivAt (fun x => a + u / (x + v)) (-u / (z+v)^2) z := by
  have den := (hasDerivAt_id z).add_const v
  simpa [Pi.div_def] using ((hasDerivAt_const z u).div den hp.ne').const_add a

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301738.main) := by
  intro h
  have hd : ∀ c, Pos c → ∀ i j, ∃ d : ℝ, HasDerivAt (fun x => F (Function.update c j x) i) d (c j) ∧ d ≠ 0 ∧ (0 < d ↔ i = j) := by
    intro c hc i j
    obtain ⟨h1,h2,h12⟩ := idx i
    have hp := add_pos (hc (i+1)) (hc (i+2))
    by_cases hij : i = j
    · subst j
      refine ⟨1 / (c (i+1) + c (i+2)), ?_, (one_div_pos.mpr hp).ne', by simp [hp]⟩
      simpa [F, Function.update_of_ne, h1, h2] using ((hasDerivAt_id (c i)).div_const (c (i+1) + c (i+2))).const_add (a i)
    · have hn := div_neg_of_neg_of_pos (neg_lt_zero.mpr (hc i)) (sq_pos_of_pos hp)
      refine ⟨-c i / (c (i+1) + c (i+2))^2, ?_, hn.ne, by simp [hij,not_lt.mpr hn.le]⟩
      rcases others i j hij with rfl | rfl
      · simpa [F, Function.update_of_ne, hij, Ne.symm h12] using dOff (a i) (c i) (c (i+2)) (c (i+1)) hp
      · simpa [F, Function.update_of_ne, hij, h12, add_comm] using dOff (a i) (c i) (c (i+1)) (c (i+2)) (by simpa [add_comm] using hp)
  have diagonal : ∀ c, Pos c → ∀ i, Tendsto (fun x => F (Function.update c i x) i) atTop atTop := by
    intro c hc i
    obtain ⟨h1,h2,_⟩ := idx i
    simpa [F, Function.update_of_ne, h1,h2] using tendsto_atTop_add_const_left atTop (a i) (tendsto_id.atTop_div_const (add_pos (hc (i+1)) (hc (i+2))))
  have off : ∀ c, Pos c → ∀ i j, j ≠ i → Tendsto (fun x => F (Function.update c j x) i) atTop (𝓝 (a i)) := by
    intro c hc i j hji
    obtain ⟨h1,h2,h12⟩ := idx i
    rcases others i j hji.symm with rfl | rfl
    · have ht : Tendsto (fun x : ℝ => x + c (i+2)) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
      simpa [F, Function.update_of_ne, Ne.symm h1, Ne.symm h12] using (tendsto_const_nhds (x := a i)).add ((tendsto_const_nhds (x := c i)).div_atTop ht)
    · have ht : Tendsto (fun x : ℝ => c (i+1) + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
      simpa [F, Function.update_of_ne, Ne.symm h2, h12] using (tendsto_const_nhds (x := a i)).add ((tendsto_const_nhds (x := c i)).div_atTop ht)
  obtain ⟨c,hc,eq⟩ := h 3 (by decide) F hd diagonal ⟨a,off⟩ (by
    intro c hc t ht
    funext i
    change a i + t*c i / (t*c (i+1) + t*c (i+2)) = _
    rw [← mul_add, mul_div_mul_left _ _ ht.ne']; rfl)
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  have e1 := eq 0 1; have e2 := eq 0 2
  change 2 + c 0 / (c 1 + c 2) = 0 + c 1 / (c 2 + c 0) at e1
  change 2 + c 0 / (c 1 + c 2) = 0 + c 2 / (c 0 + c 1) at e2
  have p : 0 < c 0 / (c 1 + c 2) := by positivity
  by_cases hh : c 1 ≤ c 2
  · have q : c 1 / (c 2 + c 0) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  · have q : c 2 / (c 0 + c 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
