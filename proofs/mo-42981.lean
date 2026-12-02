import OMAStatements.S_mo_42981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G _ hfin r hrefl hanti htrans hinv a b hab
  set g := a⁻¹ * b with hg
  have h1 : r 1 g := by
    have := hinv a⁻¹ a b hab
    simpa [hg] using this
  have hpow : ∀ k : ℕ, r 1 (g ^ k) := by
    intro k
    induction k with
    | zero => simpa using hrefl 1
    | succ k ih =>
      have := hinv g 1 (g ^ k) ih
      rw [mul_one, ← pow_succ'] at this
      exact htrans _ _ _ h1 this
  obtain ⟨n, hn, hgn⟩ := (hfin g).exists_pow_eq_one
  have h2 : r g 1 := by
    have := hinv g 1 (g ^ (n - 1)) (hpow (n - 1))
    rw [mul_one, ← pow_succ', Nat.sub_add_cancel hn, hgn] at this
    exact this
  have : g = 1 := hanti _ _ h2 h1
  rw [hg, inv_mul_eq_one] at this
  exact this
