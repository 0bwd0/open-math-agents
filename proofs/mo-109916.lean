import OMAStatements.S_mo_109916
import Mathlib
open OMA.S_mo_109916

private noncomputable def two (r : ℝ) (h : 0 < r) : MB where
  alg := BoolAlg.of Bool
  μ := fun b => if b = true then r else 0
  add := by intro x y; cases x <;> cases y <;> simp
  pos := by intro x; cases x <;> simp [h]

private theorem large (A : MB) : ∃ B : MB, B.alg = BoolAlg.of Bool ∧ ¬ Nonempty (Hom A B) := by
  let r := |A.μ ⊤| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨two r hr, rfl, ?_⟩
  rintro ⟨f⟩
  have h := f.property (⊤ : A.alg) ⊥
  rw [map_top, map_bot] at h
  simp only [MB.d, symmDiff_bot] at h
  change r ≤ A.μ ⊤ at h
  dsimp [r] at h
  linarith [le_abs_self (A.μ ⊤)]

private def boolHom (X : BoolAlg) : BoundedLatticeHom Bool X where
  toFun := fun b => if b then ⊤ else ⊥
  map_sup' := by intro a b; cases a <;> cases b <;> simp
  map_inf' := by intro a b; cases a <;> cases b <;> simp
  map_top' := rfl
  map_bot' := rfl

theorem OMA.solution : type_of% @OMA.S_mo_109916.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨boolHom X, trivial, ?_⟩
    intro f _
    ext b
    cases b
    · exact map_bot f
    · exact map_top f
  · rintro ⟨A, h⟩
    obtain ⟨B, _, hn⟩ := large A
    exact hn (h B)
  · intro h
    obtain ⟨A, η, ha⟩ := h (BoolAlg.of Bool)
    obtain ⟨B, _, hn⟩ := large A
    obtain ⟨g, _, _⟩ := ha B (boolHom B.alg)
    exact hn ⟨g⟩
  · intro h
    obtain ⟨A, η, _, ha⟩ := h ℝ
    obtain ⟨B, _, hn⟩ := large A
    have hz := B.add ⊥ ⊥ (by simp)
    simp only [bot_sup_eq] at hz
    have hz' : B.μ ⊥ = 0 := by linarith
    obtain ⟨g, _, _⟩ := ha B (fun _ => ⊥) (by intro x y; simp [MB.d, hz', dist_nonneg])
    exact hn ⟨g⟩
