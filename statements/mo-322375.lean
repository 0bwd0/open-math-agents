import Mathlib

/-! # Simple (?) question on inner product in reproducing kernel Hilbert space
https://mathoverflow.net/questions/322375

A scalar kernel is encoded in the operator-valued kernel API by taking the
value space to be ℝ: the entry `K x y` is multiplication by `K x y 1`.
The complete RKHS constructed from the kernel has dense section span, and
its inner product there is exactly the finite Gram sum. -/
namespace OMA.S_mo_322375

open scoped ComplexOrder

theorem main : ∀ (X : Type*) (K : Matrix X X (ℝ →L[ℝ] ℝ)) [Fact K.PosSemidef],
    let H := RKHS.OfKernel K
    let k := fun x : X => RKHS.kerFun H x (1 : ℝ)
    RKHS.kernel H = K ∧ (Submodule.span ℝ (Set.range k)).topologicalClosure = ⊤ ∧
    (∀ (x : X) (f : H), inner ℝ (k x) f = f x) ∧
    ∀ (m n : ℕ) (a : Fin m → ℝ) (b : Fin n → ℝ) (x : Fin m → X) (y : Fin n → X),
      inner ℝ (∑ i, a i • k (x i)) (∑ j, b j • k (y j)) =
        ∑ i, ∑ j, a i * b j * K (x i) (y j) 1 := by sorry

end OMA.S_mo_322375
