import OMAStatements.S_mo_138353
import Mathlib
open OMA.S_mo_138353
theorem OMA.solution : type_of% @OMA.S_mo_138353.main := by
  classical
  intro n D _ _ M
  let A := Algebra.adjoin ℂ (Set.range M)
  change words M (Module.finrank ℂ A - 1) = A.toSubmodule ∧ _
  have mono : Monotone (words M) := by
    intro a b hab
    apply Submodule.span_mono
    rintro x ⟨l, hl, rfl⟩
    exact ⟨l, hl.trans hab, rfl⟩
  have leA (k) : words M k ≤ A.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro x ⟨l, hl, rfl⟩
    clear hl
    induction l with
    | nil => exact A.one_mem
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact A.mul_mem (Algebra.subset_adjoin ⟨i,rfl⟩) ih
  have oneW (k) : (1 : Mat D) ∈ words M k := Submodule.subset_span ⟨[], Nat.zero_le _, rfl⟩
  have stable (k) (h : words M k = words M (k+1)) : words M k = A.toSubmodule := by
    apply le_antisymm (leA k)
    have step (i) (x) (hx : x ∈ words M k) : M i * x ∈ words M k := by
      rw [h]
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨l,hl,rfl⟩ := hy
        exact Submodule.subset_span ⟨i::l, Nat.succ_le_succ hl, rfl⟩
      | zero => simpa using (words M (k+1)).zero_mem
      | add a b _ _ ha hb => simpa [mul_add] using (words M (k+1)).add_mem ha hb
      | smul c a _ ha => simpa [mul_smul_comm] using (words M (k+1)).smul_mem c ha
    intro x hx
    change x ∈ Algebra.adjoin ℂ (Set.range M) at hx
    have act : ∀ y ∈ words M k, x * y ∈ words M k := by
      induction hx using Algebra.adjoin_induction with
      | mem z hz => obtain ⟨i,rfl⟩ := hz; exact step i
      | algebraMap c => intro y hy; simpa [Algebra.smul_def] using (words M k).smul_mem c hy
      | add a b _ _ ha hb => intro y hy; simpa [add_mul] using (words M k).add_mem (ha y hy) (hb y hy)
      | mul a b _ _ ha hb => intro y hy; simpa [mul_assoc] using ha _ (hb y hy)
    simpa using act 1 (oneW k)
  constructor
  · let d := Module.finrank ℂ A
    by_contra hne
    have growth (j) (hj : j ≤ d-1) : words M j < words M (j+1) := by
      apply lt_of_le_of_ne (mono (Nat.le_succ _))
      intro he
      apply hne
      exact le_antisymm (leA _) ((stable j he).symm.le.trans (mono hj))
    have hdim (j) (hj : j ≤ d) : j+1 ≤ Module.finrank ℂ (words M j) := by
      induction j with
      | zero =>
        have hn : words M 0 ≠ ⊥ := by
          intro hb
          have := oneW 0
          rw [hb] at this
          exact one_ne_zero this
        exact Submodule.one_le_finrank_iff.mpr hn
      | succ j ih =>
        have ht := Submodule.finrank_lt_finrank_of_lt (growth j (by omega))
        have := ih (by omega)
        omega
    have hh := hdim d le_rfl
    have hl := Submodule.finrank_mono (leA d)
    change Module.finrank ℂ (words M d) ≤ d at hl
    omega
  · intro k
    exact ⟨stable k, fun he => le_antisymm (mono (Nat.le_succ _)) ((leA _).trans he.symm.le)⟩
