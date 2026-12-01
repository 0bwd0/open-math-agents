import OMAStatements.S_mo_298971
import Mathlib

namespace OMA.S_mo_298971
variable {A : Type*} {n : ℕ} (f : (Fin n → A) → A) (S : Set A)

private theorem inc : S ⊆ cl f S :=
  fun x hx => Set.mem_iUnion.mpr ⟨0, (show x ∈ stage f S 0 from hx)⟩

private theorem stages : Monotone (stage f S) :=
  monotone_nat_of_le_succ (fun _ _ hx => Or.inl hx)

private theorem sync {m : ℕ} (a : Fin m → A) (ha : ∀ i, a i ∈ cl f S) :
    ∃ k, ∀ i, a i ∈ stage f S k := by
  classical
  choose t ht using (fun i => Set.mem_iUnion.mp (ha i))
  refine ⟨Finset.univ.sup t, fun i => ?_⟩
  exact stages f S (Finset.le_sup (Finset.mem_univ i)) (ht i)

private theorem closed_cl : Closed f (cl f S) := by
  intro a ha
  obtain ⟨k, hk⟩ := sync f S a ha
  exact Set.mem_iUnion.mpr ⟨k+1, Or.inr ⟨a, hk, rfl⟩⟩

private theorem least {T : Set A} (h : S ⊆ T) (ht : Closed f T) : cl f S ⊆ T := by
  have hstage : ∀ k, stage f S k ⊆ T := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      intro x hx
      rcases hx with hx | ⟨a, ha, rfl⟩
      · exact ih hx
      · exact ht a (fun i => ih (ha i))
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  exact hstage k hk

end OMA.S_mo_298971
open OMA.S_mo_298971

theorem OMA.solution : type_of% @OMA.S_mo_298971.main := by
  intro A n m f g
  constructor
  · constructor
    · intro pres S
      apply least
      · exact least f S ((inc g S).trans (inc f _)) (closed_cl f _)
      · exact pres _ (closed_cl g S)
    · intro h S hS a ha
      have e : cl g S = S := Set.Subset.antisymm (least g S Set.Subset.rfl hS) (inc g S)
      have hh := h S
      rw [e] at hh
      exact hh (closed_cl g (cl f S) a (fun i => inc g _ (ha i)))
  · intro diag exchange S hS a ha
    obtain ⟨k, hk⟩ := sync f S a ha
    suffices h : Closed g (stage f S k) from Set.mem_iUnion.mpr ⟨k, h a hk⟩
    clear hk ha a
    induction k with
    | zero => exact hS
    | succ k ih =>
      intro a ha
      have repr (j : Fin m) : ∃ b, (∀ i, b i ∈ stage f S k) ∧ f b = a j := by
        rcases ha j with hold | hnew
        · exact ⟨fun _ => a j, fun _ => hold, diag _⟩
        · exact hnew
      choose b hb he using repr
      apply Or.inr
      refine ⟨fun i => g (fun j => b j i), fun i => ih _ (fun j => hb j i), ?_⟩
      rw [← exchange b]
      exact congrArg g (funext he)
