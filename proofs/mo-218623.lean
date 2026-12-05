import OMAStatements.S_mo_218623
import Mathlib

/-!
Generalise: for every k, summing c / lcm k d over the table equals the signed sum over
sublists of (-1)^len / lcm k (lcm of the sublist). Induct on the list: the table step
is a difference with a mapDomain by lcm a, which turns k into lcm k a, matching the
split of sublists' (a :: xs) into those without and with a. Then take k = 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  have key : ∀ xs : List ℕ, ∀ k : ℕ,
      (OMA.S_mo_218623.lcmTable xs).sum (fun d c => (c : ℚ) / ((Nat.lcm k d : ℕ) : ℚ)) =
        (xs.sublists'.map fun ys =>
          (-1 : ℚ) ^ ys.length / ((Nat.lcm k (ys.foldr Nat.lcm 1) : ℕ) : ℚ)).sum := by
    intro xs
    induction xs with
    | nil =>
      intro k
      simp [OMA.S_mo_218623.lcmTable]
    | cons a xs ih =>
      intro k
      have hT : OMA.S_mo_218623.lcmTable (a :: xs) = OMA.S_mo_218623.lcmTable xs -
          (OMA.S_mo_218623.lcmTable xs).mapDomain (Nat.lcm a) := rfl
      rw [hT, Finsupp.sum_sub_index (fun _ _ _ => by push_cast; ring),
        Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
      have e : (fun d (c : ℤ) => (c : ℚ) / ((Nat.lcm k (Nat.lcm a d) : ℕ) : ℚ)) =
          fun d (c : ℤ) => (c : ℚ) / ((Nat.lcm (Nat.lcm k a) d : ℕ) : ℚ) := by
        funext d c
        rw [Nat.lcm_assoc]
      have hL : ∀ L : List (List ℕ),
          (L.map ((fun ys : List ℕ => (-1 : ℚ) ^ ys.length /
            ((Nat.lcm k (ys.foldr Nat.lcm 1) : ℕ) : ℚ)) ∘ List.cons a)).sum =
          -(L.map fun ys : List ℕ => (-1 : ℚ) ^ ys.length /
            ((Nat.lcm (Nat.lcm k a) (ys.foldr Nat.lcm 1) : ℕ) : ℚ)).sum := by
        intro L
        induction L with
        | nil => simp
        | cons y L ihL =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ihL,
            Function.comp_apply, List.length_cons, List.foldr_cons, ← Nat.lcm_assoc, pow_succ]
          ring
      rw [e, ih k, ih (Nat.lcm k a), List.sublists'_cons, List.map_append, List.sum_append,
        List.map_map, hL]
      ring
  intro xs
  have h1 := key xs 1
  simp only [Nat.lcm_one_left] at h1
  rw [OMA.S_mo_218623.density, h1]
