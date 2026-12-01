import OMAStatements.S_mo_250809
import Mathlib

open OMA.S_mo_250809

private theorem natural {G H : Type*} [Group G] [Group H] (f : G →* H) (x : ℕ → G) (w : Word) : f (w.eval x) = w.eval (fun i => f (x i)) := by
  induction w with
  | var => rfl
  | one => exact map_one f
  | mul u v hu hv => simp only [Word.eval, map_mul, hu, hv]
  | inv u hu => simp only [Word.eval, map_inv, hu]

private theorem contEval {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (w : Word) : Continuous (fun x : ℕ → G => w.eval x) := by
  induction w with
  | var i => exact continuous_apply i
  | one => exact continuous_const
  | mul u v hu hv => exact hu.mul hv
  | inv u hu => exact hu.inv

theorem OMA.solution : type_of% @OMA.S_mo_250809.main := by
  intro F P _ _ _ _ j hj W e he hi
  let K := verbal W F
  let C := (K.map j).topologicalClosure
  have closed : IsClosed (C : Set P) := isClosed_closure
  have dense : DenseRange (fun x : ℕ → F => fun i => j (x i)) := DenseRange.piMap (fun _ => hj)
  have allval (w : Word) (hw : w ∈ W) (y : ℕ → P) : w.eval y ∈ C := by
    have h : IsClosed {x : ℕ → P | w.eval x ∈ C} := closed.preimage (contEval w)
    apply closure_minimal (t := {x : ℕ → P | w.eval x ∈ C}) _ h (dense y)
    rintro _ ⟨x, rfl⟩
    change w.eval (fun i => j (x i)) ∈ C
    rw [← natural]
    apply subset_closure
    exact ⟨w.eval x, Subgroup.subset_closure ⟨w, hw, x, rfl⟩, rfl⟩
  have stable (a : P ≃* P) (ha : Continuous a) : ∀ z ∈ C, a z ∈ C := by
    have hK : K ≤ C.comap (a.toMonoidHom.comp j) := by
      apply (Subgroup.closure_le _).2
      rintro _ ⟨w, hw, x, rfl⟩
      change (a.toMonoidHom.comp j) (w.eval x) ∈ C
      rw [natural]
      exact allval _ hw _
    apply closure_minimal (t := a ⁻¹' (C : Set P)) _ (closed.preimage ha)
    rintro _ ⟨x, hx, rfl⟩
    exact hK hx
  change e '' (C : Set P) = (C : Set P)
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact stable e he z hz
  · intro z hz
    exact ⟨e.symm z, stable e.symm hi z hz, e.apply_symm_apply z⟩
