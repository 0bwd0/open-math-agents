import OMAStatements.S_mo_405950
-- Credit: @Oceanswave

/-!
For the first conjunct, any interpolating polynomial obviously maps equal nodes to equal
values; conversely, when the prescribed values depend only on the node, Lagrange
interpolation on the image of `i ↦ (q / π)^i` yields a polynomial matching every
condition. For the second and third conjuncts, `(2 : ℚ_[2]) / 2 = 1`, so the conditions
at indices `0` and `1` force `(1 : ℚ_[2]) = 2`, contradicting `CharZero ℚ_[2]`.
-/

private lemma exists_poly_eval_eq {K : Type} [Field K] [DecidableEq K]
    (S : Finset K) (r : K → K) :
    ∃ P : Polynomial K, ∀ a ∈ S, P.eval a = r a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert b s hbs ih =>
    obtain ⟨Q, hQ⟩ := ih
    let M : Polynomial K := ∏ c ∈ s, (Polynomial.X - Polynomial.C c)
    have hMb : M.eval b ≠ 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun c hc => by
        rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        exact sub_ne_zero.mpr (fun h => hbs (h ▸ hc))
    refine ⟨Q + Polynomial.C ((r b - Q.eval b) / M.eval b) * M, fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | has
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      rw [div_mul_cancel₀ _ hMb, add_sub_cancel]
    · have hMa : M.eval a = 0 := by
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero has ?_
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hMa, mul_zero,
        add_zero, hQ a has]

theorem OMA.solution : type_of% @OMA.S_mo_405950.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ q π N
    constructor
    · rintro ⟨P, hP⟩ i j hij
      rw [← hP i, ← hP j, hij]
    · intro h
      classical
      let x : Fin (N + 1) → K := fun i => (q / π) ^ (i : ℕ)
      let S : Finset K := Finset.univ.image x
      let r : K → K := fun a =>
        if ha : ∃ i : Fin (N + 1), x i = a then π ^ (ha.choose : ℕ) else 0
      obtain ⟨P, hP⟩ := exists_poly_eval_eq S r
      refine ⟨P, fun i => ?_⟩
      have hi : x i ∈ S := Finset.mem_image_of_mem x (Finset.mem_univ i)
      have hev : P.eval (x i) = r (x i) := hP (x i) hi
      change P.eval (x i) = π ^ (i : ℕ)
      rw [hev]
      have hex : ∃ j : Fin (N + 1), x j = x i := ⟨i, rfl⟩
      dsimp only [r]
      rw [dif_pos hex]
      exact h hex.choose i hex.choose_spec
  · rintro ⟨f, hf⟩
    have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
    have h0 := hf 0
    have h1 := hf 1
    rw [div_self h2, pow_zero, pow_zero] at h0
    rw [div_self h2, pow_one, pow_one] at h1
    have h12 : (1 : ℚ_[2]) + 0 = 1 + 1 := by
      rw [add_zero, one_add_one_eq_two]
      exact h0.symm.trans h1
    exact zero_ne_one (add_left_cancel h12)
  · intro N hN ⟨P, hP⟩
    have h2 : (2 : ℚ_[2]) ≠ 0 := two_ne_zero
    have h0 := hP ⟨0, Nat.zero_lt_succ N⟩
    have h1 := hP ⟨1, Nat.succ_lt_succ hN⟩
    dsimp only at h0 h1
    rw [div_self h2, pow_zero, pow_zero] at h0
    rw [div_self h2, pow_one, pow_one] at h1
    have h12 : (1 : ℚ_[2]) + 0 = 1 + 1 := by
      rw [add_zero, one_add_one_eq_two]
      exact h0.symm.trans h1
    exact zero_ne_one (add_left_cancel h12)
