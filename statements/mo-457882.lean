import Mathlib

/-!
# Prime-to-$p$ quotients of ${\rm PSL}_{2}(\mathbb{Z}_{p})$
[Source](https://mathoverflow.net/questions/457882)
-/

namespace OMA.S_mo_457882

abbrev SL2 (p : ℕ) [Fact p.Prime] := Matrix.SpecialLinearGroup (Fin 2) ℤ_[p]

def pmOne (p : ℕ) [Fact p.Prime] : Subgroup (SL2 p) where
  carrier := {1, -1}
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  one_mem' := Or.inl rfl
  inv_mem' := by
    rintro a (rfl | rfl) <;> simp

instance pmOne_normal (p : ℕ) [Fact p.Prime] : (pmOne p).Normal where
  conj_mem := by
    rintro n (rfl | rfl) g
    · simp
    · right; simp

abbrev PSL2 (p : ℕ) [Fact p.Prime] := SL2 p ⧸ pmOne p

def proPrimeToP (p : ℕ) [Fact p.Prime] : Type :=
  { x : ∀ N : { N : Subgroup (PSL2 p) // N.Normal ∧ IsOpen (N : Set (PSL2 p)) ∧ ¬ p ∣ N.index },
      PSL2 p ⧸ N.1 //
    ∀ (N M : { N : Subgroup (PSL2 p) // N.Normal ∧ IsOpen (N : Set (PSL2 p)) ∧ ¬ p ∣ N.index })
      (h : N.1 ≤ M.1),
      letI := N.2.1; letI := M.2.1
      QuotientGroup.map N.1 M.1 (MonoidHom.id (PSL2 p)) h (x N) = x M }

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    Subsingleton (proPrimeToP p) ∧
    ¬ ∃ (H : Type) (_ : Group H) (_ : Finite H) (_ : TopologicalSpace H) (_ : DiscreteTopology H)
        (f : PSL2 p →* H),
      Continuous f ∧ Function.Surjective f ∧ ¬ p ∣ Nat.card H ∧
      ∃ A : Subgroup H, (∀ x y : A, x * y = y * x) ∧ ¬ IsCyclic A := by
  sorry

end OMA.S_mo_457882
