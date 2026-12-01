import Mathlib

/-! # Concerning the two leading monomials in a Jacobian or Weyl pair
https://mathoverflow.net/questions/335655
-/
namespace OMA.S_mo_335655

/-- Normal monomials have the form `x^(i/r) y^j`. -/
abbrev Idx := ℤ × ℕ
abbrev Poly := Idx →₀ ℂ
noncomputable def mon (i : ℤ) (j : ℕ) (c : ℂ) : Poly := Finsupp.single (i,j) c

def lower (r : ℕ) (w : ℤ) (a : Poly) : Prop :=
  ∀ u ∈ a.support, u.1 - (r : ℤ) * u.2 < w

/-- Positive-order contractions in the PBW product of two monomials;
order zero cancels when taking a commutator. -/
noncomputable def contractions (r : ℕ) (u v : Idx) (c d : ℂ) : Poly :=
  ∑ k ∈ Finset.range u.2, mon (u.1 + v.1 - (r : ℤ) * (k+1)) (u.2 + v.2 - (k+1))
    (c*d*(u.2.choose (k+1)) * ∏ h ∈ Finset.range (k+1), ((v.1 : ℂ) / r - h))

/-- The bracket on a pair of basis terms: Jacobian or reversed Weyl commutator. -/
noncomputable def term (weyl : Bool) (r : ℕ) (u v : Idx) (c d : ℂ) : Poly :=
  if weyl then contractions r v u d c - contractions r u v c d
  else mon (u.1+v.1-r) (u.2+v.2-1) (c*d*((u.1 : ℂ)*v.2 - (u.2 : ℂ)*v.1)/r)

noncomputable def bracket (weyl : Bool) (r : ℕ) (p q : Poly) : Poly :=
  p.sum fun u c => q.sum fun v d => term weyl r u v c d

def Necessary (weyl : Bool) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (n : ℤ), n ≠ 0 → ∀ (l m : ℂ), l ≠ 0 → m ≠ 0 →
    ∀ (A B : Poly), lower r n A → lower r (-n) B →
    (∃ c : ℂ, c ≠ 0 ∧ bracket weyl r (mon (n+r) 1 l + A) (mon (-n) 0 m + B) = mon 0 0 c) →
    (∀ u ∈ A.support, u.2 = 0) ∧ B = 0

theorem main : ¬ Necessary false ∧ ¬ Necessary true := by sorry
end OMA.S_mo_335655
