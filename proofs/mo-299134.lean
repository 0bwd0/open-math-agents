import OMAStatements.S_mo_299134
import Mathlib

open OMA.S_mo_299134

private theorem principalClosure {T : Type} (s : Set T) (x : T) : (pure x : Ultrafilter T) ∈ closure (pure '' s) ↔ x ∈ s := by
  constructor
  · intro h
    exact closure_minimal (t := {u : Ultrafilter T | s ∈ u}) (by rintro _ ⟨a, ha, rfl⟩; exact ha) (ultrafilter_isClosed_basic s) h
  · exact fun h => subset_closure ⟨x, h, rfl⟩

private def seg : PartialOp (ℕ × ℕ) where
  mul a b z := a.2 < b.1 ∧ z = (a.1, b.2)
  functional := by rintro a b x y ⟨_, rfl⟩ ⟨_, rfl⟩; rfl
  assoc := by
    intro a b c z
    constructor
    · rintro ⟨_, ⟨hab, rfl⟩, hbc, rfl⟩
      exact ⟨_, ⟨hbc, rfl⟩, hab, rfl⟩
    · rintro ⟨_, ⟨hbc, rfl⟩, hab, rfl⟩
      exact ⟨_, ⟨hab, rfl⟩, hbc, rfl⟩

private theorem full {T : Type} (r : T → T → T → Prop) (h : Adeq r Set.univ) : SubAdeq r Set.univ Set.univ := by
  refine ⟨fun _ hx => hx, by simp, h, ?_⟩
  intro F hF
  exact ⟨F, hF, fun _ _ hy => hy⟩

theorem OMA.solution : type_of% @OMA.S_mo_299134.main := by
  classical
  constructor
  · intro l hl hAll
    have hs : Adeq seg.mul Set.univ := by
      intro F _
      refine ⟨(F.sup Prod.snd + 1, 0), trivial, ?_⟩
      intro x hx
      exact ⟨_, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hx), rfl⟩
    have h : Adeq (ProdOp seg l) Set.univ := by
      intro F _
      refine ⟨fun i => (F.sup (fun a => (a i).2) + 1, 0), trivial, ?_⟩
      intro x hx
      exact ⟨fun i => ((x i).1, 0), fun i => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (a i).2) hx), rfl⟩⟩
    have cfg : Config seg l Set.univ Set.univ := ⟨full _ h, fun _ => trivial, full _ h, fun _ _ _ _ _ _ _ => trivial⟩
    let y : Fin l → ℕ × ℕ := fun _ => (0, 0)
    have hh := hAll _ seg _ _ hs cfg (show pure y ∈ pure '' Set.univ from ⟨y, trivial, rfl⟩)
    simp only [I, Set.mem_iInter] at hh
    obtain ⟨z, hz⟩ := ((principalClosure _ y).1 (hh y trivial)).2
    exact (Nat.lt_irrefl 0) (hz ⟨0, hl⟩).1
  · intro S p
    have hp (y : S) : pure y ∈ delta p ↔ ∀ x, y ∈ phi p.mul x := by simp only [delta, Set.mem_iInter, principalClosure]
    constructor
    · ext y
      exact (hp y).trans Set.mem_iInter.symm
    · constructor
      · exact fun h x y => (hp y).1 (h ⟨y, rfl⟩) x
      · rintro h _ ⟨y, rfl⟩
        exact (hp y).2 (fun x => h x y)
