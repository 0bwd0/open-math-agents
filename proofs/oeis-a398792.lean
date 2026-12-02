import OMAStatements.S_oeis_a398792

open OMA.S_oeis_a398792 Finset

namespace CollatzPairs

lemma count_succ (n r : ℕ) :
    oddCount (n+1) r = oddCount n r + (if collatz^[n] r % 2 = 1 then 1 else 0) := by
  simp only [oddCount, card_filter, sum_range_succ]

lemma step_shift (x t : ℕ) :
    collatz (x + 2*t) = collatz x + (if x % 2 = 1 then 3 else 1)*t := by
  unfold collatz
  split_ifs <;> omega

lemma shift (n r d : ℕ) :
    oddCount n (r + 2^n*d) = oddCount n r ∧
    collatz^[n] (r + 2^n*d) = collatz^[n] r + 3^(oddCount n r)*d := by
  induction n generalizing d with
  | zero => simp [oddCount]
  | succ n ih =>
    rw [pow_succ, Nat.mul_assoc]
    obtain ⟨hc, hv⟩ := ih (2*d)
    have he : 3^(oddCount n r)*(2*d) = 2*(3^(oddCount n r)*d) := by ring
    rw [he] at hv
    constructor
    · simp [count_succ, hc, hv, Nat.add_mod]
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hv, step_shift, count_succ]
      split_ifs <;> simp [pow_succ] <;> ring

def good (n r : ℕ) : Prop :=
  collatz^[n] r = collatz^[n] (r+1) ∧ oddCount n r = oddCount n (r+1)

lemma extend {n r : ℕ} (h : good n r) : good (n+1) r := by
  obtain ⟨hv, hc⟩ := h
  unfold good
  simp [Function.iterate_succ_apply', count_succ, hv, hc]

lemma lift {n r : ℕ} (h : good n r) : good n (r+2^n) := by
  obtain ⟨hv, hc⟩ := h
  have h₀ := shift n r 1
  have h₁ := shift n (r+1) 1
  simp only [mul_one] at h₀ h₁
  unfold good
  rw [show r+2^n+1 = r+1+2^n by omega, h₀.1, h₁.1, h₀.2, h₁.2, hv, hc]
  exact ⟨rfl, rfl⟩

end CollatzPairs

open CollatzPairs

theorem OMA.solution : type_of% @OMA.S_oeis_a398792.main := by
  classical
  intro n
  let S := (range (2^n)).filter (good n)
  let T := (range (2^(n+1))).filter (good (n+1))
  have counts (m : ℕ) : a m = ((range (2^m)).filter (good m)).card := by
    unfold a
    apply congrArg Finset.card
    ext r
    simp [good]
  rw [counts, counts]
  change 2 * S.card ≤ T.card
  let f := fun r : ℕ => r + 2^n
  have hdis : Disjoint S (S.image f) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨r, _, rfl⟩ := mem_image.mp hy
    have hlt := mem_range.mp (mem_filter.mp hx).1
    dsimp [f] at hlt
    omega
  have sub : S ∪ S.image f ⊆ T := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨hr, hg⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; rw [pow_succ]; omega), extend hg⟩
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp h
      obtain ⟨hr, hg⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hr; dsimp [f]; rw [pow_succ]; omega),
        extend (lift hg)⟩
  have h := card_le_card sub
  rw [card_union_of_disjoint hdis, card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)] at h
  omega
