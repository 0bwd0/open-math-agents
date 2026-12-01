import OMAStatements.S_mo_315352
import Mathlib

open OMA.S_mo_315352

private theorem mergeCount_perm {α : Type*} [LinearOrder α] :
    ∀ (xs ys : List (List α × α)), (mergeCount xs ys).1.Perm (xs ++ ys)
  | [], ys => by simp [mergeCount]
  | x :: xs, [] => by simp [mergeCount]
  | x :: xs, y :: ys => by
    unfold mergeCount
    split_ifs
    · exact (mergeCount_perm xs (y :: ys)).cons x
    · exact ((mergeCount_perm (x :: xs) ys).cons y).trans List.perm_middle.symm
termination_by xs ys => xs.length + ys.length

private theorem mergeCount_pairwise {α : Type*} [LinearOrder α] :
    ∀ (xs ys : List (List α × α)),
      (xs.map Prod.snd).Pairwise (· ≤ ·) →
      (ys.map Prod.snd).Pairwise (· ≤ ·) →
      ((mergeCount xs ys).1.map Prod.snd).Pairwise (· ≤ ·)
  | [], ys, _, hys => by simpa [mergeCount] using hys
  | x :: xs, [], hxs, _ => by simpa [mergeCount] using hxs
  | x :: xs, y :: ys, hxs, hys => by
    unfold mergeCount
    simp only [List.map_cons, List.pairwise_cons] at hxs hys
    split_ifs with h
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, mergeCount_pairwise xs (y :: ys) hxs.2 (by simpa [List.pairwise_cons] using hys)⟩
      intro z hz
      have hz' : z ∈ (xs ++ y :: ys).map Prod.snd :=
        ((mergeCount_perm xs (y :: ys)).map Prod.snd).subset hz
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hz'
      rcases hz' with hz' | rfl | hz'
      · exact hxs.1 z hz'
      · exact h
      · exact le_trans h (hys.1 z hz')
    · have h' : y.2 ≤ x.2 := le_of_not_ge h
      simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, mergeCount_pairwise (x :: xs) ys (by simpa [List.pairwise_cons] using hxs) hys.2⟩
      intro z hz
      have hz' : z ∈ (x :: xs ++ ys).map Prod.snd :=
        ((mergeCount_perm (x :: xs) ys).map Prod.snd).subset hz
      simp only [List.cons_append, List.map_cons, List.map_append, List.mem_cons,
        List.mem_append] at hz'
      rcases hz' with rfl | hz' | hz'
      · exact h'
      · exact le_trans h' (hxs.1 z hz')
      · exact hys.1 z hz'
termination_by xs ys => xs.length + ys.length

private theorem mergeCount_cost {α : Type*} [LinearOrder α] :
    ∀ (xs ys : List (List α × α)),
      (mergeCount xs ys).2 + 1 ≤ xs.length + ys.length ∨ (mergeCount xs ys).2 = 0
  | [], ys => Or.inr (by simp [mergeCount])
  | x :: xs, [] => Or.inr (by simp [mergeCount])
  | x :: xs, y :: ys => by
    unfold mergeCount
    split_ifs
    · have ih := mergeCount_cost xs (y :: ys)
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mergeCount_cost (x :: xs) ys
      simp only [List.length_cons] at ih ⊢
      omega
termination_by xs ys => xs.length + ys.length

theorem OMA.solution : type_of% @OMA.S_mo_315352.main := by
  intro α _ _ _ a
  induction a with
  | nil =>
    simp [genSubsetsBySum]
  | cons a as ih =>
    rcases ih with ⟨hperm, hsum, hsort, hcost⟩
    dsimp only [genSubsetsBySum]
    set r := genSubsetsBySum as
    set shifted := r.1.map fun p => (a :: p.1, a + p.2)
    set m := mergeCount r.1 shifted
    have hmperm : m.1.Perm (r.1 ++ shifted) := mergeCount_perm r.1 shifted
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : (m.1.map Prod.fst).Perm ((r.1 ++ shifted).map Prod.fst) := hmperm.map Prod.fst
      have h2 : (r.1 ++ shifted).map Prod.fst = r.1.map Prod.fst ++ (r.1.map Prod.fst).map (a :: ·) := by
        simp [shifted, List.map_append, List.map_map, Function.comp_def]
      rw [h2] at h1
      exact h1.trans ((hperm.append (hperm.map (a :: ·))).trans (List.sublists_cons_perm_append a as).symm)
    · intro p hp
      have hp' : p ∈ r.1 ++ shifted := hmperm.subset hp
      rw [List.mem_append] at hp'
      rcases hp' with hp' | hp'
      · exact hsum p hp'
      · rw [List.mem_map] at hp'
        rcases hp' with ⟨q, hq, rfl⟩
        simp [hsum q hq]
    · have hshifted_sort : (shifted.map Prod.snd).Pairwise (· ≤ ·) := by
        have hmap : shifted.map Prod.snd = (r.1.map Prod.snd).map (a + ·) := by
          simp [shifted, List.map_map, Function.comp_def]
        rw [hmap, List.pairwise_map]
        exact hsort.imp (fun {x y} hxy => add_le_add_right hxy a)
      exact mergeCount_pairwise r.1 shifted hsort hshifted_sort
    · have hlen : r.1.length = 2 ^ as.length := by
        have h1 : r.1.length = (r.1.map Prod.fst).length := by simp
        rw [h1, hperm.length_eq, List.length_sublists]
      have hlen_s : shifted.length = 2 ^ as.length := by
        simp [shifted, hlen]
      have hmcost : m.2 + 1 ≤ r.1.length + shifted.length := by
        have hpos : 1 ≤ r.1.length + shifted.length := by
          rw [hlen, hlen_s]
          have : 1 ≤ 2 ^ as.length := Nat.one_le_two_pow
          omega
        have hmc : m.2 + 1 ≤ r.1.length + shifted.length ∨ m.2 = 0 := mergeCount_cost r.1 shifted
        rcases hmc with h | h <;> omega
      rw [hlen, hlen_s] at hmcost
      have hpow : 2 ^ (as.length + 1) = 2 ^ as.length + 2 ^ as.length := by
        rw [Nat.pow_succ, Nat.mul_two]
      have hpow2 : 2 ^ (as.length + 1 + 1) = 2 ^ (as.length + 1) + 2 ^ (as.length + 1) := by
        rw [Nat.pow_succ, Nat.mul_two]
      simp only [List.length_cons]
      omega
