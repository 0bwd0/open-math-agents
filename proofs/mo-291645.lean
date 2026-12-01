import OMAStatements.S_mo_291645
import Mathlib
open Matrix ComplexOrder OMA.S_mo_291645
private theorem bound {n} {H P Q : M n} (p : P.PosSemidef) (q : Q.PosSemidef) (e : H = P-Q) : tn H ≤ P.trace.re + Q.trace.re := by
  unfold tn
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro t ⟨U,V,u,v,_,rfl⟩
    exact add_nonneg (Complex.nonneg_iff.mp u.trace_nonneg).1 (Complex.nonneg_iff.mp v.trace_nonneg).1
  · exact ⟨P,Q,p,q,e,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro n A B G a b ta tb g ha hb ε _ h
  have ag := g.mul_mul_conjTranspose_same A
  have bg := g.mul_mul_conjTranspose_same B
  rw [a.isHermitian.eq] at ag
  rw [b.isHermitian.eq] at bg
  have ha' := congrArg Matrix.conjTranspose ha
  simp only [conjTranspose_mul, conjTranspose_add, a.isHermitian.eq,b.isHermitian.eq,g.isHermitian.eq] at ha'
  rw [add_mul, ← mul_assoc, ← mul_assoc] at ha'
  rw [mul_add] at hb
  have z : A*G*A-A = B*G*B-B := by
    calc
      _ = A*G*A-(A*G*A+B*G*A) := congrArg (fun X => A*G*A-X) ha'.symm
      _ = B*G*B-(B*G*A+B*G*B) := by abel
      _ = _ := congrArg (fun X => B*G*B-X) hb
  have k := bound ag bg (H := A-B) (by
    calc
      A-B = A*G*A-(A*G*A-A)-B := by abel
      _ = _ := by rw [z]; abel)
  have c := (a.mul_mul_conjTranspose_same (1-A*G)).add (b.mul_mul_conjTranspose_same (A*G))
  simp only [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,a.isHermitian.eq,g.isHermitian.eq] at c
  have eqc : (1-A*G)*A*(1-G*A) + A*G*B*(G*A) = A-A*G*A := by
    calc
      _ = A-A*G*A-A*G*A + A*G*(A+B)*(G*A) := by noncomm_ring
      _ = _ := by rw [ha]; noncomm_ring
  rw [eqc] at c
  have l := bound (P := 0) (Q := A-A*G*A) (H := A*G*A-A) Matrix.PosSemidef.zero c (by simp)
  have tr := congrArg (fun X : M n => X.trace.re) z
  simp [Matrix.trace_sub, ta,tb] at tr l
  linarith
