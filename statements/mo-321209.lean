import Mathlib
/-! # Dimensions of Lie algebra powers of irreducible representations
https://mathoverflow.net/questions/321209

Structure constants in an ordered basis: `c a b i` is the i-th coefficient of the bracket. The equations defining `inv3` are the diagonal adjoint action on contravariant three-tensors. We seek even a nonabelian metabelian example.
-/
namespace OMA.S_mo_321209
abbrev C (n : ℕ) := Fin n → Fin n → Fin n → ℂ
abbrev T (n : ℕ) := (Fin n × Fin n × Fin n) → ℂ
def killed {n : ℕ} (c : C n) (v : T n) := ∀ a i j k, (∑ b, (c a b i * v (b,j,k) + c a b j * v (i,b,k) + c a b k * v (i,j,b))) = 0
noncomputable def inv3 {n : ℕ} (c : C n) : Submodule ℂ (T n) where
 carrier := {v | killed c v}
 zero_mem' := by intro a i j k; simp
 add_mem' := by
  intro v w hv hw a i j k
  simp only [Pi.add_apply, mul_add, add_add_add_comm, Finset.sum_add_distrib, hv a i j k, hw a i j k, add_zero]
 smul_mem' := by intro r v hv a i j k; simp only [Pi.smul_apply, smul_eq_mul]; simp_rw [mul_left_comm _ r, ← mul_add]; rw [← Finset.mul_sum, hv a i j k, mul_zero]
theorem main : ∃ (n : ℕ) (c : C n),
 (∀ a b i, c a b i = -c b a i) ∧
 (∀ a b d i, (∑ t, (c b d t * c a t i + c d a t * c b t i + c a b t * c d t i)) = 0) ∧
 (∃ a b i, c a b i ≠ 0) ∧
 (∀ a b d e i, (∑ t, ∑ u, c a b t * c d e u * c t u i) = 0) ∧
 Module.finrank ℂ (inv3 c) = 8 := by sorry
end OMA.S_mo_321209
