import OMAStatements.S_mo_94992
import Mathlib

open OMA.S_mo_94992 Finset

private theorem read_build (r : ℕ) (f : ℤ → ℕ) (t : ℤ) :
    readRow r (row r f) t = if -(r:ℤ) ≤ t ∧ t ≤ r then f t else 0 := by
  unfold readRow row
  by_cases h : 0 ≤ t + r
  · rw [if_pos h]
    have hc := Int.toNat_of_nonneg h
    by_cases ht : t ≤ r
    · rw [if_pos (And.intro (by omega) ht), Array.getElem?_eq_getElem (by simp; omega), Array.getElem_ofFn]
      simp [hc]
    · rw [if_neg (by omega)]
      have hi : 2*r+1 ≤ (t+r).toNat := by omega
      rw [Array.getElem?_eq_none (by simpa using hi)]
      rfl
  · rw [if_neg h, if_neg (by omega)]

private theorem next_count (a : ℕ → ℤ) (k : ℕ) (t : ℤ) :
    ways a (k+1) t = ways a k t + ways a k (t-a k) := by
  unfold ways
  rw [range_add_one, powerset_insert, filter_union, filter_image]
  have hn {s : Finset ℕ} (h : s ∈ (range k).powerset) : k ∉ s :=
    fun hk => (notMem_range_self (mem_powerset.mp h hk))
  have he : ((range k).powerset.filter fun s => ∑ i ∈ insert k s, a i = t) =
      ((range k).powerset.filter fun s => ∑ i ∈ s, a i = t-a k) := by
    apply filter_congr
    intro s hs
    rw [sum_insert (hn hs)]
    omega
  rw [he, card_union_of_disjoint, card_image_of_injOn]
  · intro s hs u hu eq
    have h₁ := hn (mem_filter.mp hs).1
    have h₂ := hn (mem_filter.mp hu).1
    simpa [h₁, h₂] using congrArg (fun v : Finset ℕ => v.erase k) eq
  · apply disjoint_left.mpr
    intro s hs hi
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    exact hn (mem_filter.mp hs).1 (mem_insert_self ..)

private theorem vanishes (a : ℕ → ℤ) (n M k : ℕ) (hk : k ≤ n)
    (hb : ∀ i < n, |a i| ≤ (M:ℤ)) (t : ℤ) (ht : ¬ (-((n*M:ℕ):ℤ) ≤ t ∧ t ≤ (n*M:ℕ))) :
    ways a k t = 0 := by
  unfold ways
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  have hs' := mem_filter.mp hs
  have sub := mem_powerset.mp hs'.1
  obtain rfl := hs'.2
  have bound := calc
    |∑ i ∈ s, a i| ≤ ∑ i ∈ s, |a i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ s, (M:ℤ) := sum_le_sum fun i hi => hb i (lt_of_lt_of_le (mem_range.mp (sub hi)) hk)
    _ ≤ ∑ i ∈ range k, (M:ℤ) := sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = (k:ℤ)*M := by simp
  apply ht
  apply abs_le.mp
  push_cast
  exact bound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))

theorem OMA.solution : type_of% @OMA.S_mo_94992.main := by
  intro a n M hb
  generalize hr : n*M = r
  suffices H : ∀ k ≤ n, (∀ t, readRow r (dp a r k).1 t = ways a k t) ∧
      (dp a r k).2 = (k+1)*(2*r+1) from H n le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro t
      simp only [dp, read_build]
      by_cases h : t = 0
      · subst t; simp [ways, filter_singleton]
      · simp [ways, filter_singleton, h, Ne.symm h]
    · simp [dp, row]
  | succ k ih =>
    intro hk
    obtain ⟨ihv, ihc⟩ := ih (by omega)
    constructor
    · intro t
      simp only [dp, read_build]
      split_ifs with h
      · rw [ihv, ihv, next_count]
      · subst r; exact (vanishes a n M _ hk hb t h).symm
    · simp only [dp, row, Array.size_ofFn, ihc]
      ring
