import OMAStatements.S_mo_275240
import Mathlib

theorem OMA.aux275240 {V : Type} {G : SimpleGraph V} (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), (Even p.length ↔ c u = c v) := by
  intro u v p
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.even_add_one]
    have hne : c u ≠ c v := c.valid h
    rw [ih]
    constructor
    · intro h1
      have := Fin.exists_fin_two.mp ⟨c u, rfl⟩
      omega
    · intro h1 h2
      exact hne (h1.trans h2.symm)

theorem OMA.solution : type_of% @OMA.S_mo_275240.main := by
  intro V G
  refine ⟨fun v p => by simp, fun hc v p => ?_⟩
  obtain ⟨c⟩ := hc
  have he : Even p.length := (OMA.aux275240 c p).mpr rfl
  simp only [List.map_const', List.prod_replicate, SimpleGraph.Walk.length_edges]
  exact he.neg_one_pow
