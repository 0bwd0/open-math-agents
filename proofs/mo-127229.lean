import OMAStatements.S_mo_127229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127229.main := by
  intro V _ G k c hk hodd hinj hadj S hS
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨i, j, l, hi, hj, hl, hij, hil, hjl⟩ := Finset.two_lt_card_iff.mp hcon
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hl
  have key : ∀ x y : Fin k, x ≠ y → c x ∈ S → c y ∈ S → OMA.S_mo_127229.CycAdj k x y := by
    intro x y hxy hx hy
    by_contra h
    exact hS _ hx _ hy ((hadj x y hxy).mpr h)
  have h1 := key i j hij hi hj
  have h2 := key i l hil hi hl
  have h3 := key j l hjl hj hl
  have e1 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have e2 : (i : ℕ) ≠ l := fun h => hil (Fin.ext h)
  have e3 : (j : ℕ) ≠ l := fun h => hjl (Fin.ext h)
  have := i.isLt
  have := j.isLt
  have := l.isLt
  unfold OMA.S_mo_127229.CycAdj at h1 h2 h3
  omega
