import Mathlib
/-! # The inverse of sum of two positive matrices with almost orthogonal supports
https://mathoverflow.net/questions/291645 -/
namespace OMA.S_mo_291645
open Matrix ComplexOrder
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
/-- Base norm (trace norm on Hermitian matrices), via positive decompositions. -/
noncomputable def tn {n} (H : M n) : ℝ := sInf {t | ∃ P Q : M n, P.PosSemidef ∧ Q.PosSemidef ∧ H = P-Q ∧ t = P.trace.re + Q.trace.re}
/-- G is the inverse on the joint support: right multiplication by G(A+B)
fixes both inputs. This includes the ordinary inverse and the support inverse. -/
theorem main : ∀ {n : ℕ} (A B G : M n), A.PosSemidef → B.PosSemidef → A.trace = 1 → B.trace = 1 → G.PosSemidef → A*G*(A+B) = A → B*G*(A+B) = B → ∀ ε : ℝ, 0 ≤ ε → 2-ε ≤ tn (A-B) → tn (A*G*A-A) ≤ ε/2 := by sorry
end OMA.S_mo_291645
