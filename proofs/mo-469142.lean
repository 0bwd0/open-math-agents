import OMAStatements.S_mo_469142
import Mathlib

open OMA.S_mo_469142

private theorem calcWays {m : ℕ} (s : Bool) (n : ℕ) (c : Fin m → ℕ) (p : Option (Fin m)) :
    (counted s n c p).card = ways s n c p := by
  classical
  induction n generalizing c p with
  | zero =>
    by_cases h : ∀ i, c i = 0
    · simp [counted, words, ways, Finset.filter_singleton, allowed, h]
    · have h' : ¬ ∀ i, 0 = c i := fun hh => h (fun i => (hh i).symm)
      simp [counted, words, ways, allowed, h, h']
  | succ n ih =>
    let F (a : Fin m) := if 0 < c a ∧ (s = false ∨ p ≠ some a) then
      (counted s n (remOne c a) (some a)).image (List.cons a) else ∅
    have he : counted s (n+1) c p = Finset.univ.biUnion F := by
      unfold counted
      rw [words, Finset.filter_biUnion]
      congr 1
      funext a
      rw [Finset.filter_image]
      by_cases h : 0 < c a ∧ (s = false ∨ p ≠ some a)
      · simp only [F, if_pos h, counted]
        congr 1
        apply Finset.filter_congr
        intro w _
        simp only [allowed, h.2, true_and]
        apply and_congr_left
        intro _
        constructor
        · intro hc i
          by_cases e : a = i
          · subst i
            specialize hc a
            simp [List.count_cons_self, remOne] at *
            omega
          · simpa [remOne, e, List.count_cons_of_ne e] using hc i
        · intro hc i
          by_cases e : a = i
          · subst i
            specialize hc a
            simp [remOne] at hc
            rw [List.count_cons_self]
            omega
          · simpa [remOne, e, List.count_cons_of_ne e] using hc i
      · simp only [F, if_neg h]
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro w hw
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨_, hc, ha⟩ := Finset.mem_filter.mp hv
        apply h
        refine ⟨?_, ha.1⟩
        specialize hc a
        rw [List.count_cons_self] at hc
        omega
    rw [he, Finset.card_biUnion, ways]
    · apply Finset.sum_congr rfl
      intro a _
      by_cases h : 0 < c a ∧ (s = false ∨ p ≠ some a)
      · simp [F, h, Finset.card_image_of_injective _ List.cons_injective, ih]
      · simp [F, h]
    · intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro w hw hw'
      simp only [F] at hw hw'
      split at hw
      · split at hw'
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hw'
          exact hab (List.cons.inj hu).1.symm
        · exact Finset.notMem_empty _ hw'
      · exact Finset.notMem_empty _ hw

theorem OMA.solution : type_of% @OMA.S_mo_469142.main := by
  constructor
  · intro n m c _ _ _ _
    exact calcWays _ _ _ _
  · intro n _
    simp only [calcWays]
