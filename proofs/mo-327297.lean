import OMAStatements.S_mo_327297

open OMA.S_mo_327297

def OMA.X_mo_327297.L : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (0, 5), (1, 2), (1, 4), (1, 5), (2, 3), (2, 5), (3, 4)]

def OMA.X_mo_327297.E : Adj 6 := fun a b =>
  decide ((a.val, b.val) ∈ OMA.X_mo_327297.L ∨ (b.val, a.val) ∈ OMA.X_mo_327297.L)

theorem OMA.solution : type_of% @OMA.S_mo_327297.main := by
  refine ⟨6, 2, OMA.X_mo_327297.E, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
