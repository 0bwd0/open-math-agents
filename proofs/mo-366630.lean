import OMAStatements.S_mo_366630
import Mathlib

private def leafGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj a b := a.isNone ≠ b.isNone
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ => not_ne_iff.mpr rfl⟩

private theorem noReturn (n : ℕ) (v : Option (Fin n)) (p : (leafGraph n).Walk v v)
    (hp : 0 < p.length) : ¬ (p.IsTrail ∨ p.edges.IsChain (· ≠ ·)) := by
  intro h
  have hc : p.edges.IsChain (· ≠ ·) := h.elim (fun t => List.Pairwise.isChain t.edges_nodup) id
  clear h
  cases p with
  | nil => simp at hp
  | @cons _ b _ ab q =>
    cases q with
    | nil => exact (leafGraph n).loopless.irrefl _ ab
    | @cons _ c _ bc r =>
      cases r with
      | nil => exact (List.isChain_cons_cons.mp hc).1 Sym2.eq_swap
      | @cons _ d _ cd s =>
        have h1 := (List.isChain_cons_cons.mp hc).1
        have h2 := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
        cases v <;> cases b <;> cases c <;> cases d <;>
          first | exact ab rfl | exact bc rfl | exact cd rfl | exact h1 Sym2.eq_swap | exact h2 Sym2.eq_swap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366630.main) := by
  rintro ⟨B, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max B 0)
  have hm' : B < (m : ℝ) := lt_of_le_of_lt (le_max_left ..) hm
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (le_max_right ..) hm
  let n := m*m
  letI : DecidableRel (leafGraph n).Adj := fun a b => inferInstanceAs (Decidable (a.isNone ≠ b.isNone))
  let x : Option (Fin n) → ℝ := fun a => a.elim (m : ℝ) (fun _ => 1)
  have hx : x ≠ 0 := fun e => hm0.ne' (congrFun e none)
  apply hm'.not_ge (h _ (leafGraph n) (noReturn n) m x hx ?_)
  funext i
  cases i <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_option, SimpleGraph.adjMatrix, leafGraph, x, n, Matrix.of_apply]
