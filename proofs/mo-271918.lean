import OMAStatements.S_mo_271918
import Mathlib
open OMA.S_mo_271918
private theorem below {n t} [NeZero t] (P : Fin t → Form n) (j : Fin t) (x : V n) : P j x ≤ peak P x := Finset.le_sup' (fun i => P i x) (Finset.mem_univ j)
private theorem att {n t} [NeZero t] (P : Fin t → Form n) (x : V n) : ∃ j, peak P x = P j x := by
  obtain ⟨j, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => P i x)
  exact ⟨j,h⟩
private theorem two {n} (P : Fin 2 → Form n) (x : V n) : peak P x - peak P (-x) = P 0 x + P 1 x := by
  have eqn (y : V n) : peak P y = max (P 0 y) (P 1 y) := by
    apply le_antisymm
    · obtain ⟨j,h⟩ := att P y
      rw [h]; fin_cases j <;> simp
    · exact max_le (below P 0 y) (below P 1 y)
  rw [eqn, eqn]; simp only [map_neg]; rcases le_total (P 0 x) (P 1 x) with h|h <;> simp [max_eq_left, max_eq_right, h, neg_le_neg h] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_271918.main := by
  classical
  intro n k _ _ m s hs L
  have cover (x : V n) : ∃ a, x ∈ cell L a := by
    choose a ha using fun i => att (L i) x
    exact ⟨a, fun i j => (below (L i) j x).trans_eq (ha i)⟩
  have reg (a) (x : V n) (hx : x ∈ cell L a) : signedSum s L x = slope s L a x := by
    simp only [signedSum, OMA.S_mo_271918.slope, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact le_antisymm (Finset.sup'_le _ _ (fun j _ => hx i j)) (below _ _ _)
  refine ⟨cover,reg,?_,?_⟩
  · rintro rfl
    refine ⟨∑ i, s i • (L i 0 + L i 1), fun x => ?_⟩
    simp only [signedSum, ← Finset.sum_sub_distrib, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, ← mul_sub, two]
  · intro d hd
    constructor
    · rintro ⟨t, ht, P, hP⟩ a
      have low (j : Fin t) (b) (x) (hx : x ∈ cell L b) : P j x ≤ d * slope s L b x := by
        rw [← reg b x hx, hP]; exact below _ _ _
      suffices h : ∃ j, ∀ x ∈ cell L a, P j x = d * slope s L a x by
        obtain ⟨j,hj⟩ := h
        exact ⟨P j,hj,low j⟩
      by_contra! hn
      choose x hx hne using hn
      let y := ∑ j, x j
      have hy : y ∈ cell L a := by
        intro i q
        simp only [y, map_sum]
        exact Finset.sum_le_sum fun j _ => hx j i q
      obtain ⟨u,hu⟩ := att P y
      have hlt : P u y < d * slope s L a y := by
        simp only [y, map_sum, Finset.mul_sum]
        apply Finset.sum_lt_sum
        · exact fun j _ => low u a _ (hx j)
        · exact ⟨u,Finset.mem_univ _,lt_of_le_of_ne (low u a _ (hx u)) (hne u)⟩
      rw [← reg a y hy, hP, hu] at hlt
      exact lt_irrefl _ hlt
    · intro h
      choose p he hl using h
      let A := Fin m → Fin k
      let e := Fintype.equivFin A
      haveI : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
      refine ⟨_, inferInstance, fun j => p (e.symm j), fun x => ?_⟩
      obtain ⟨a,ha⟩ := cover x
      rw [reg a x ha]
      apply le_antisymm
      · rw [← he a x ha]
        simpa using below (fun j => p (e.symm j)) (e a) x
      · exact Finset.sup'_le _ _ fun j _ => hl (e.symm j) a x ha
