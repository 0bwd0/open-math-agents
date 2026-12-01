import OMAStatements.S_mo_362228
import Mathlib

open OMA.S_mo_362228

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362228.main) := by
  intro h
  obtain ⟨θ, _, bound⟩ := h 3 (by decide) (by decide)
  obtain ⟨m, hm⟩ := exists_nat_gt (θ ^ 3)
  let e : Fin (m+1) → V 3 (m+1) := fun i j => if j = i then 1 else 0
  let A := Finset.univ.image e
  have hinj : Function.Injective e := by
    intro i j eq
    by_contra hn
    have hi := congrFun eq i
    simp [e, hn] at hi
  have hc : A.card = m+1 := by simp [A, Finset.card_image_of_injective _ hinj]
  have hd : OnlyDegenerate A := by
    intro x hx y hy z _ a ha b _ c _ hxy _ _
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    left
    by_contra hn
    have hij : i ≠ j := fun hh => hn (congrArg e hh)
    by_cases hik : i = k
    · subst k
      have he := congrFun hxy j
      simp [e, Ne.symm hij] at he
    · have he := congrFun hxy i
      simp [e, hij, hik] at he
  have hb := bound (m+1) (by omega) A hd
  rw [hc] at hb
  push_cast at hb
  linarith
