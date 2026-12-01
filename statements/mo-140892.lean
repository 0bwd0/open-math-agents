import Mathlib
/-! # The norm of a polynomial in a skew polynomial ring
https://mathoverflow.net/questions/140892
-/
namespace OMA.S_mo_140892
open Polynomial
/-- Row-coordinate matrix of right multiplication by `∑ f_k(T) x^k`,
where `T=x^m`, in the left basis `1,x,...,x^(m-1)`. -/
noncomputable def rightMat {K : Type*} [Field K] {m : ℕ} [NeZero m]
    (s : K ≃+* K) (f : Fin m → K[X]) : Matrix (Fin m) (Fin m) K[X] :=
  fun i j => (f (j-i)).map ((s ^ i.val).toRingHom) * (if j < i then X else 1)
/-- Coefficientwise membership in the fixed field, hence the norm belongs even to F[T]. -/
theorem main : ∀ {K : Type*} [Field K] (s : K ≃+* K) (m : ℕ) [NeZero m],
    orderOf s = m → ∀ (f : Fin m → K[X]) (n : ℕ),
    s ((rightMat s f).det.coeff n) = (rightMat s f).det.coeff n := by sorry
end OMA.S_mo_140892
