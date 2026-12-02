import OMAStatements.S_mo_145263

theorem OMA.solution : type_of% @OMA.S_mo_145263.main := by
  intro p q hp hq hp₃ hpq hnext
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two (by omega)
  let m := (p + q) / 2
  have hpm : p < m := by dsimp [m]; omega
  have hmq : m < q := by dsimp [m]; omega
  have hm₀ : m ≠ 0 := by omega
  have hsum : p + q = 2 * m := by dsimp [m]; omega
  have hm : ¬ m.Prime := hnext m hpm hmq
  have hlen : 2 ≤ m.primeFactorsList.length := by
    cases h : m.primeFactorsList with
    | nil =>
        have hem := (Nat.primeFactorsList_eq_nil m).mp h
        omega
    | cons r rs =>
        cases rs with
        | nil =>
            have hr : r.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [h])
            have he : r = m := by simpa [h] using Nat.prod_primeFactorsList hm₀
            exact (hm (he ▸ hr)).elim
        | cons s ss => simp
  have he := (Nat.perm_primeFactorsList_mul (a := 2) (b := m) (by decide) hm₀).length_eq
  rw [Nat.primeFactorsList_prime Nat.prime_two, List.length_append] at he
  rw [hsum]
  simp only [List.length_cons, List.length_nil] at he
  omega
