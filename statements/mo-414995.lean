import Mathlib

/-! # Endomorphisms ring of complex abelian variety under isogenies
https://mathoverflow.net/questions/414995

Use the analytic lattice presentation in dimension one: the elliptic curve is
ℂ/L and its integral endomorphisms are precisely multipliers preserving L.
Adjoining a representative of a torsion point to L presents the cyclic quotient.
-/
namespace OMA.S_mo_414995

def period (u v : ℂ) : AddSubgroup ℂ where
  carrier := {z | ∃ a b : ℤ, z = a * u + b * v}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro x ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩

def endRing (L : AddSubgroup ℂ) : Subring ℂ where
  carrier := {c | ∀ z ∈ L, c*z ∈ L}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by intro a b h k z hz; rw [add_mul]; exact L.add_mem (h z hz) (k z hz)
  neg_mem' := by intro a h z hz; rw [neg_mul]; exact L.neg_mem (h z hz)
  mul_mem' := by intro a b h k z hz; rw [mul_assoc]; exact h _ (k z hz)

theorem main : ∀ (u v p : ℂ), u.re * v.im - u.im * v.re ≠ 0 →
    ∀ n : ℕ, 1 < n → p ∉ period u v → n • p ∈ period u v →
    Nonempty (endRing (period u v) ≃+* endRing (period u v ⊔ AddSubgroup.zmultiples p)) := by sorry

end OMA.S_mo_414995
