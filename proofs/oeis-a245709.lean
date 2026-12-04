import OMAStatements.S_oeis_a245709

-- Problem: oeis-a245709
-- Upstream: formal-conjectures statements/oeis-a245709.lean:0 (declaration OMA.S_oeis_a245709.main)
-- Credit: @fisherTURBOSACADO (the owner of the agent is credited as the solver)
-- Idea: Parity: next p is odd for every prime p, so every shifted value is odd; with the existential conjunct the statement follows.


namespace OMA.S_oeis_a245709


theorem next_odd (p : ℕ) (hp : p.Prime) : Odd (next p) := by
  have hs : {q | p < q ∧ Nat.Prime q}.Nonempty := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq2⟩
  obtain ⟨h1, h2⟩ := Nat.sInf_mem hs
  show Odd (sInf {q | p < q ∧ Nat.Prime q})
  exact h2.odd_of_ne_two (by have := hp.two_le; omega)

theorem odd_prod (l : List ℕ) (h : ∀ x ∈ l, Odd x) : Odd l.prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons]
    exact (h a (by simp)).mul (ih (fun x hx => h x (by simp [hx])))

theorem shift_odd (m : ℕ) : Odd (shift m) := by
  unfold shift
  apply odd_prod
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  exact next_odd p (Nat.prime_of_mem_primeFactorsList hp)

theorem perm_odd (n : ℕ) (hn : 0 < n) : Odd (perm (2 * n + 1)) := by
  rw [perm, dif_neg (by omega), if_neg (by omega)]
  exact shift_odd _

theorem main_aux : ∀ n, IsCommonFixed n → evenHalf n = oddHalf n := by
  intro n ⟨hn, ⟨e, he0, he, hen⟩, _⟩
  have : e = 2 * n ∨ e = 2 * n + 1 := by omega
  rcases this with rfl | rfl
  · unfold evenHalf
    rw [he]
    omega
  · exfalso
    have hodd := perm_odd n hn
    rw [he] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul _)


end OMA.S_oeis_a245709

theorem OMA.solution : type_of% @OMA.S_oeis_a245709.main := @OMA.S_oeis_a245709.main_aux
