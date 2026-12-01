import OMAStatements.S_mo_392341
import Mathlib
open OMA.S_mo_392341

theorem OMA.solution : type_of% @OMA.S_mo_392341.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ _ => -1, fun _ => 0, fun R => ⟨fun _ => (R : ℤ) + 1, ?_, ?_⟩⟩
    · intro i
      simp
      exact le_trans (by norm_num : (-1 : ℚ) ≤ 0) (Nat.cast_nonneg R)
    · intro h
      have hh := h 0
      norm_num at hh
      omega
  · intro R
    let A : Fin 2 → Fin 1 → ℚ := fun i _ => if i = 0 then 1 else -1
    let b : Fin 2 → ℚ := fun i => if i = 0 then (R : ℚ) + 1 else 0
    refine ⟨A, b, ⟨R+1, ?_⟩, fun _ => (R : ℤ) + 1, ?_, ?_⟩
    · intro x hx j
      have h := hx 0
      have g := hx 1
      simp [A,b] at h g
      have hu : x 0 ≤ (R : ℤ) + 1 := by exact_mod_cast h
      have hn := Int.natAbs_of_nonneg g
      fin_cases j
      change (x 0).natAbs ≤ R + 1
      omega
    · intro i
      fin_cases i <;> simp [A,b]
      exact le_trans (by norm_num : (-1 : ℚ) ≤ 0) (Nat.cast_nonneg R)
    · intro h
      have hh := h 0
      norm_num at hh
      omega
  · intro D n
    let T := (Fin n → ↥(D n)) × ↥(D n)
    let good (s : Finset T) (x : Fin n → ℤ) := ∀ t ∈ s, (∑ j, (t.1 j : ℚ) * (x j : ℚ)) ≤ (t.2 : ℚ)
    let P (s : Finset T) (k : ℕ) := ∀ x, good s x → within k x
    let f (s : Finset T) := if h : ∃ k, P s k then h.choose else 0
    refine ⟨Finset.univ.sup f, ?_⟩
    intro m A b hA hb hbnd x hx
    let row (i : Fin m) : T := (fun j => ⟨A i j, hA i j⟩, ⟨b i, hb i⟩)
    let s := Finset.univ.image row
    have eqv (y) : good s y ↔ y ∈ pts A b := by
      constructor
      · intro h i
        exact h (row i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · intro h t ht
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact h i
    obtain ⟨k,hk⟩ := hbnd
    have he : ∃ k, P s k := ⟨k,fun y hy => hk y ((eqv y).mp hy)⟩
    have hf : P s (f s) := by simpa [f,he] using he.choose_spec
    intro j
    exact (hf x ((eqv x).mpr hx) j).trans (Finset.le_sup (Finset.mem_univ s))
