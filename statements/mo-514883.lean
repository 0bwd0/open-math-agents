import Mathlib

/-! # Qualitative data about restrictions of automorphisms to characteristic subgroups of free groups
https://mathoverflow.net/questions/514883
-/
namespace OMA.S_mo_514883

/-- The eigenvalues on the complex dual of the abelianization: a covector
is equivalently a character into the additive group of complex numbers. In
finite dimension the dual has the same eigenvalues as the original map. -/
def Eigen (G : Type*) [Group G] (f : G → G) (z : ℂ) : Prop :=
  ∃ a : G →* Multiplicative ℂ, (∃ x, (a x).toAdd ≠ 0) ∧
    ∀ x, (a (f x)).toAdd = z * (a x).toAdd

def res {G : Type*} [Group G] (N : Subgroup G) [h : N.Characteristic] (φ : G ≃* G) (x : N) : N :=
  ⟨φ x, by
    have hx : (x : G) ∈ Subgroup.comap φ.toMonoidHom N := by
      rw [h.fixed φ]; exact x.property
    exact hx⟩

/-- Every old eigenvalue persists. Also, finite order in the *outer*
automorphism group suffices for finite order on the restricted abelianization. -/
theorem main : ∀ (n : ℕ) (N : Subgroup (FreeGroup (Fin (n+1)))) [N.FiniteIndex]
    [N.Characteristic] (φ : FreeGroup (Fin (n+1)) ≃* FreeGroup (Fin (n+1))),
    (∀ z, Eigen _ φ z → Eigen _ (res N φ) z) ∧
    (∀ (k : ℕ), 0 < k → (∃ c, ∀ x, φ^[k] x = c * x * c⁻¹) →
      ∀ x : N, Abelianization.of ((res N φ)^[k * N.index] x) = Abelianization.of x) := by sorry

end OMA.S_mo_514883
