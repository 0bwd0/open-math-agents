import Mathlib

/-!
# Monoid prime ideals and prime congruences
[Source](https://mathoverflow.net/questions/234993)

On a commutative monoid with zero `M`:
1. The zero-class `{x | c x 0}` of any prime congruence `c` is a prime ideal.
2. For any prime ideal `P`, the Rees congruence `reesCon P` is a prime congruence
   if and only if `M \ P` is cancellative, and this fails in general (e.g. in `ZMod 6`).
3. For any prime ideal `P`, the fiber of prime congruences with zero-class `P` is
   order-isomorphic to the lattice of subgroups of the Grothendieck group of the
   multiplicative submonoid `M \ P`.
-/

namespace OMA.S_mo_234993

/-- A prime ideal of a commutative monoid with zero `M`. -/
def IsPrimeIdeal {M : Type*} [CommMonoidWithZero M] (P : Set M) : Prop :=
  (0 : M) ∈ P ∧ (1 : M) ∉ P ∧ (∀ x ∈ P, ∀ y : M, x * y ∈ P) ∧
    (∀ x y : M, x * y ∈ P → x ∈ P ∨ y ∈ P)

/-- A prime congruence on a commutative monoid with zero `M`: `0 ≁ 1`, no zero
divisors, and cancellative away from `0`. -/
def IsPrimeCon {M : Type*} [CommMonoidWithZero M] (c : Con M) : Prop :=
  ¬ c 0 1 ∧ (∀ x y : M, c (x * y) 0 → c x 0 ∨ c y 0) ∧
    (∀ x y s : M, ¬ c s 0 → c (x * s) (y * s) → c x y)

/-- The zero-class (null ideal) of a congruence on a commutative monoid with zero. -/
def zeroClass {M : Type*} [CommMonoidWithZero M] (c : Con M) : Set M :=
  {x : M | c x 0}

/-- The complement `M \ P` of a prime ideal `P` as a submonoid of `M`. -/
def complSubmonoid {M : Type*} [CommMonoidWithZero M] (P : Set M) (hP : IsPrimeIdeal P) :
    Submonoid M where
  carrier := Pᶜ
  one_mem' := hP.2.1
  mul_mem' hx hy hxy := (hP.2.2.2 _ _ hxy).elim hx hy

/-- The Rees congruence associated to a prime ideal `P`: identifies all elements of `P`
and leaves elements outside `P` distinct. -/
def reesCon {M : Type*} [CommMonoidWithZero M] (P : Set M) (hP : IsPrimeIdeal P) : Con M where
  r x y := x = y ∨ (x ∈ P ∧ y ∈ P)
  iseqv :=
    ⟨fun _ => Or.inl rfl,
     fun h => h.elim (fun e => Or.inl e.symm) (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩),
     fun h1 h2 => by
       rcases h1 with rfl | ⟨hx, hy⟩
       · exact h2
       · rcases h2 with rfl | ⟨_, hz⟩
         · exact Or.inr ⟨hx, hy⟩
         · exact Or.inr ⟨hx, hz⟩⟩
  mul' := by
    rintro x₁ y₁ x₂ y₂ (rfl | ⟨hx₁, hy₁⟩) (rfl | ⟨hx₂, hy₂⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by rw [mul_comm]; exact hP.2.2.1 _ hx₂ _, by rw [mul_comm]; exact hP.2.2.1 _ hy₂ _⟩
    · exact Or.inr ⟨hP.2.2.1 _ hx₁ _, hP.2.2.1 _ hy₁ _⟩
    · exact Or.inr ⟨hP.2.2.1 _ hx₁ _, hP.2.2.1 _ hy₁ _⟩

theorem main :
    (∀ {M : Type*} [CommMonoidWithZero M] (c : Con M),
      IsPrimeCon c → IsPrimeIdeal (zeroClass c)) ∧
    (∀ {M : Type*} [CommMonoidWithZero M] (P : Set M) (hP : IsPrimeIdeal P),
      IsPrimeCon (reesCon P hP) ↔
        ∀ x y s : M, x ∉ P → y ∉ P → s ∉ P → x * s = y * s → x = y) ∧
    (∃ (P : Set (ZMod 6)) (hP : IsPrimeIdeal P), ¬ IsPrimeCon (reesCon P hP)) ∧
    (∀ {M : Type*} [CommMonoidWithZero M] (P : Set M) (hP : IsPrimeIdeal P),
      Nonempty ({c : Con M // IsPrimeCon c ∧ zeroClass c = P} ≃o
        Subgroup (Algebra.GrothendieckGroup (complSubmonoid P hP)))) := by
  sorry

end OMA.S_mo_234993
