import OMAStatements.S_mo_476259
import Mathlib

open Polynomial OMA.S_mo_476259

private theorem word_len (n : ℕ) : ∀ s ∈ words n, List.length s = n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    intro s hs
    simp only [words, List.mem_append, List.mem_map] at hs
    rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp [ih t ht]

private noncomputable def off (s : List Bool) : Polynomial ℤ :=
  if s.head? = some true then 0 else weight s

private theorem sums_add (l : List (List Bool)) (f g : List Bool → Polynomial ℤ) :
    (l.map (fun s => f s + g s)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons s l ih => simp [ih]; ring

private theorem split_weight (n : ℕ) : ((words (n+1)).map weight).sum =
    2 * ((words n).map weight).sum + (((n+1 : ℕ) : Polynomial ℤ) * X - 1) * ((words n).map off).sum := by
  let c : Polynomial ℤ := ((n+1 : ℕ) : Polynomial ℤ) * X - 1
  have hm : (words n).map (weight ∘ List.cons true) =
      (words n).map (fun s => weight s + c * off s) := by
    apply List.map_congr_left
    intro s hs
    by_cases h : s.head? = some true <;> simp [Function.comp_def, weight, off, h, c, word_len n s hs] <;> ring
  simp only [words, List.map_append, List.sum_append, List.map_map, hm]
  change ((words n).map weight).sum + ((words n).map (fun s => weight s + c * off s)).sum = _
  rw [sums_add, List.sum_map_mul_left]
  dsimp [c]
  ring

private theorem off_sum (n : ℕ) : ((words (n+1)).map off).sum = ((words n).map weight).sum := by
  simp [words, List.map_map, Function.comp_def, off, weight]

theorem OMA.solution : type_of% @OMA.S_mo_476259.main := by
  intro G h0 h1 hr n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [words, weight] using h1
    | succ n =>
      rw [split_weight, ← ih n (by omega)]
      have ho : ((words n).map off).sum = G n := by
        cases n with
        | zero => simp [words, off, weight, h0]
        | succ k => rw [off_sum, ← ih k (by omega)]
      rw [ho]
      linear_combination hr n
