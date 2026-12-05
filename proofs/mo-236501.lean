import OMAStatements.S_mo_236501
import Mathlib

open OMA.S_mo_236501 in
theorem OMA.solution : type_of% @OMA.S_mo_236501.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro R hR
    obtain ⟨hr, ht, ha, hc⟩ := hR
    have cyc : ∀ x y z : W, x ∈ refls → y ∈ refls → z ∈ refls →
        conjugate x = y → conjugate y = z → conjugate z = x → x ≠ z → y ≠ z →
        (R x y → False) ∧ (R y x → False) := by
      intro x y z hx hy hz cx cy cz xz yz
      constructor
      · intro h
        have h1 : R y z := by have := hc x hx y hy h; rwa [cx, cy] at this
        have h2 : R z x := by have := hc y hy z hz h1; rwa [cy, cz] at this
        exact xz (ha x hx z hz (ht x hx y hy z hz h h1) h2)
      · intro h
        have h1 : R z y := by have := hc y hy x hx h; rwa [cx, cy] at this
        have h2 : R x z := by have := hc z hz y hy h1; rwa [cy, cz] at this
        exact yz (ha y hy z hz (ht y hy x hx z hz h h2) h1)
    have m1 : simple₁ ∈ refls := by decide
    have m2 : simple₂ ∈ refls := by decide
    have m3 : (Equiv.swap 2 0 : W) ∈ refls := by decide
    have c1 : conjugate simple₁ = simple₂ := by decide
    have c2 : conjugate simple₂ = Equiv.swap 2 0 := by decide
    have c3 : conjugate (Equiv.swap 2 0) = simple₁ := by decide
    have d12 : simple₁ ≠ simple₂ := by decide
    have d23 : simple₂ ≠ Equiv.swap 2 0 := by decide
    have d13 : simple₁ ≠ Equiv.swap 2 0 := by decide
    have A := cyc _ _ _ m1 m2 m3 c1 c2 c3 d13 d23
    have B := cyc _ _ _ m2 m3 m1 c2 c3 c1 d12.symm d13.symm
    have C := cyc _ _ _ m3 m1 m2 c3 c1 c2 d23.symm d12
    have key : onIndices R = fun a b => a = b := by
      funext a b
      apply propext
      constructor
      · intro h
        fin_cases a <;> fin_cases b
        all_goals first
          | rfl
          | exact absurd h A.1 | exact absurd h A.2
          | exact absurd h B.1 | exact absurd h B.2
          | exact absurd h C.1 | exact absurd h C.2
      · intro h
        subst h
        fin_cases a
        · exact hr _ m1
        · exact hr _ m2
        · exact hr _ m3
    rw [key]
    unfold idealCount
    convert (show (ideals (fun a b : Index => a = b)).card = 8 by decide)
  · unfold idealCount
    convert (show (ideals rootLE).card = 5 by decide)
  · unfold onIndices
    decide
  · intro h
    have := h.2.2.2 simple₁ (by decide) (Equiv.swap 2 0) (by decide) (by decide)
    revert this
    decide
