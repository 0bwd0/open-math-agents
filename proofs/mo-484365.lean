import OMAStatements.S_mo_484365
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_484365.main := by
  intro R _ _ _ n m hnil
  constructor
  · intro heq I hI
    by_contra! h
    have aux (k : ℕ) : ∀ x ∈ I, (∀ a ∈ m ^ k, a * x = 0) → x = 0 := by
      induction k with
      | zero =>
        intro x hx hkill
        simpa using hkill 1 (by simp)
      | succ k ih =>
        intro x hx hkill
        apply h x hx
        rw [← heq]
        apply Submodule.mem_colon.mpr
        intro y hy
        change x * y = 0
        apply ih _ (I.mul_mem_right _ hx)
        intro a ha
        rw [mul_left_comm]
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          hkill (a * y) (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hy)
    apply hI
    apply le_antisymm _ bot_le
    intro x hx
    apply aux (n + 1) x hx
    intro a ha
    rw [hnil] at ha
    change a = 0 at ha
    simp [ha]
  · intro hmeet
    ext x
    constructor
    · intro hx
      by_cases hzero : x = 0
      · simp [hzero]
      have hI : Ideal.span ({x} : Set R) ≠ ⊥ := by
        intro hI0
        have hx0 : x ∈ (⊥ : Ideal R) := by
          rw [← hI0]
          exact Ideal.subset_span (by simp)
        exact hzero hx0
      obtain ⟨z, hzI, hzm, hz0⟩ := hmeet _ hI
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hzI
      have hrm : r ∉ m := by
        intro hrm
        apply hz0
        rw [← hr, mul_comm]
        exact Submodule.mem_colon.mp hx r hrm
      obtain ⟨u, rfl⟩ := IsLocalRing.notMem_maximalIdeal.mp hrm
      have hmem := (m ^ n).mul_mem_left (↑u⁻¹ : R) hzm
      rw [← hr, ← mul_assoc] at hmem
      simpa using hmem
    · intro hx
      apply Submodule.mem_colon.mpr
      intro y hym
      have hprod : x * y ∈ m ^ (n + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hx hym
      rw [hnil] at hprod
      exact hprod
