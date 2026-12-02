import OMAStatements.S_mo_261315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_261315.main := by
  intro n S _ _ _ _ E hsq hanti hirr l hl r Γ hΓ t d
  have comm : ∀ (i : Fin n) (l : List (Fin n)), E i * (l.map E).prod =
      ((-1 : ℂ) ^ (l.length + l.count i)) • ((l.map E).prod * E i) := by
    intro i l
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.count_cons]
      by_cases hji : j = i
      · subst hji
        have hs : (-1 : ℂ) ^ (l.length + 1 + (l.count j + 1)) = (-1) ^ (l.length + l.count j) := by
          rw [show l.length + 1 + (l.count j + 1) = l.length + l.count j + 2 by ring, pow_add]
          norm_num
        simp only [beq_self_eq_true, if_true]
        rw [hs]
        conv_lhs => rw [ih]
        rw [mul_smul_comm, mul_assoc]
      · rw [← mul_assoc, hanti i j (Ne.symm hji), neg_mul, mul_assoc, ih, mul_smul_comm]
        have : (j == i) = false := by simpa using hji
        simp only [this, Bool.false_eq_true, if_false, add_zero]
        rw [show l.length + 1 + l.count i = (l.length + l.count i) + 1 by ring, pow_succ, mul_neg_one,
          neg_smul, mul_assoc]
  have commΓ : ∀ i, E i * Γ = ((-1 : ℂ) ^ (l.length + l.count i)) • (Γ * E i) := by
    intro i
    simp only [Γ, mul_smul_comm, smul_mul_assoc, comm i l]
    rw [smul_comm]
  have tz : ∀ i, E i * Γ = -(Γ * E i) → t = 0 := by
    intro i h
    have h1 : t = LinearMap.trace ℂ S ((Γ * E i) * E i) := by
      simp only [t, mul_assoc, hsq, mul_one]
    have h2 : LinearMap.trace ℂ S ((Γ * E i) * E i) = LinearMap.trace ℂ S ((E i * Γ) * E i) := by
      rw [LinearMap.trace_mul_comm, ← mul_assoc]
    rw [h, neg_mul, map_neg, ← h1] at h2
    rw [h1] at h2 ⊢
    linear_combination h2 / 2
  have odd_neg : ∀ i, Odd (l.length + l.count i) → t = 0 := by
    intro i ho
    apply tz i
    rw [commΓ i, ho.neg_one_pow, neg_one_smul]
  by_cases hl0 : l = []
  · subst hl0
    simp only [if_true]
    simp [t, d, Γ, LinearMap.trace_one]
  simp only [hl0, if_false]
  by_cases hc : (∃ i, i ∉ l) ∨ Even l.length
  · simp only [hc, if_true]
    by_cases he : Even l.length
    · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil l hl0
      apply odd_neg j
      rw [List.count_eq_one_of_mem hl hj]
      exact he.add_one
    · obtain ⟨i, hi⟩ := hc.resolve_right he
      apply odd_neg i
      rw [List.count_eq_zero_of_not_mem hi, add_zero]
      exact Nat.not_even_iff_odd.mp he
  · simp only [hc, if_false]
    push Not at hc
    obtain ⟨hall, hodd⟩ := hc
    have hcomm : ∀ i, E i * Γ = Γ * E i := by
      intro i
      rw [commΓ i, List.count_eq_one_of_mem hl (hall i)]
      rw [(Nat.not_even_iff_odd.mp hodd).add_one.neg_one_pow, one_smul]
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue Γ
    have hU : Module.End.eigenspace Γ c = ⊤ := by
      rcases hirr (Module.End.eigenspace Γ c) (by
        intro i x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        have := congrArg (fun F : Module.End ℂ S => F x) (hcomm i)
        simp only [Module.End.mul_apply] at this
        rw [← this, hx, map_smul]) with h | h
      · exact absurd h hc
      · exact h
    have hΓc : Γ = c • 1 := by
      ext x
      have : x ∈ Module.End.eigenspace Γ c := by rw [hU]; trivial
      rw [Module.End.mem_eigenspace_iff] at this
      simpa using this
    have hc2 : c ^ 2 = 1 := by
      obtain ⟨x, hx⟩ := exists_ne (0 : S)
      have := congrArg (fun F : Module.End ℂ S => F x) hΓ
      simp only [hΓc, smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply] at this
      have h2 : (c ^ 2 - 1) • x = 0 := by rw [sub_smul, this, one_smul, sub_self]
      rcases smul_eq_zero.mp h2 with h | h
      · linear_combination h
      · exact absurd h hx
    have ht : t = c * d := by
      simp only [t, d, hΓc, map_smul, LinearMap.trace_one, smul_eq_mul]
    rw [ht]
    have : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp this with h | h
    · left; rw [show c = 1 by linear_combination h, one_mul]
    · right; rw [show c = -1 by linear_combination h, neg_one_mul]
