import OMAStatements.S_mo_152578
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_152578.main := by
  intro V G n c e hn i j
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩ h
    exact c.valid huv (e.injective h)
  · intro hij
    set k := e.symm j with hk
    have hik : i ≠ k := by
      intro h; apply hij; rw [h, hk]; simp
    by_contra hno
    push Not at hno
    have hno' : ∀ u v, G.Adj u v → c u = i → c v ≠ k := by
      intro u v h hu hv
      exact hno u v h hu (by rw [hv, hk]; simp)
    -- merge color k into color i
    let c' : V → {x : Fin n // x ≠ k} := fun v =>
      if h : c v = k then ⟨i, hik⟩ else ⟨c v, h⟩
    have hc' : G.Coloring {x : Fin n // x ≠ k} := SimpleGraph.Coloring.mk c' (by
      intro u v huv heq
      simp only [c'] at heq
      by_cases hu : c u = k <;> by_cases hv : c v = k <;> simp [hu, hv] at heq
      · exact c.valid huv (hu.trans hv.symm)
      · exact hno' v u huv.symm heq.symm hu
      · exact hno' u v huv heq hv
      · exact c.valid huv heq)
    have h1 := (hc'.colorable).chromaticNumber_le
    have hcard : Fintype.card {x : Fin n // x ≠ k} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hcard] at h1
    have hn1 : 1 ≤ n := by
      rcases n with _ | n
      · exact k.elim0
      · omega
    have := hn.trans h1
    norm_cast at this
    omega
