import OMAStatements.S_mo_283201
import Mathlib
open OMA.S_mo_283201

theorem OMA.solution : type_of% @OMA.S_mo_283201.main := by
  intro p m n u v w z hp hpos hcop hir hL hdet
  obtain ⟨r,t,hrt⟩ := hcop
  let k := -t*n
  have hk : m*k+n=p*(r*n) := by dsimp [k]; linear_combination -n*hrt
  have col (U V : ℤ) (h : p ∣ m*U+n*V) : p ∣ U-k*V := by
    obtain ⟨l,hl⟩ := h
    refine ⟨r*U+t*l, ?_⟩
    dsimp [k]; linear_combination -U*hrt+t*hl
  obtain ⟨A,hA⟩ := col u v ((hL u v).2 ⟨1,0,by ring,by ring⟩)
  obtain ⟨B,hB⟩ := col w z ((hL w z).2 ⟨0,1,by ring,by ring⟩)
  obtain ⟨i,j,hi,hj⟩ := (hL p 0).1 ⟨m,by ring⟩
  obtain ⟨l,o,hl,ho⟩ := (hL k 1).1 ⟨r*n,by simpa using hk⟩
  have H : (u*z-w*v)*(i*o-j*l)=p := calc
    _ = (u*i+w*j)*(v*l+z*o)-(u*l+w*o)*(v*i+z*j) := by ring
    _ = p := by rw [← hi, ← hj, ← ho]; ring
  have D : u*z-w*v=p*(A*z-B*v) := by linear_combination z*hA-v*hB
  rw [D] at H
  have HH : (A*z-B*v)*(i*o-j*l)=1 := by apply mul_left_cancel₀ (ne_of_gt hpos); simpa [mul_assoc] using H
  have he : A*z-B*v=1 ∨ A*z-B*v= -1 := Int.eq_one_or_neg_one_of_mul_eq_one HH
  let E := A*z-B*v
  have ee : E^2=1 := by rcases he with h|h <;> simp [E,h]
  refine ⟨k,m+2*p*k,k^2+r*n,E,A,B,E*v,E*z,rfl,⟨r-2*t*k,t,by linear_combination hrt⟩,?_,he,by simpa [E,mul_comm] using D,?_,?_⟩
  · intro x y; unfold Q; linear_combination y^2*hk
  · change A*(E*z)-B*(E*v)=1; calc
      _ = E^2 := by dsimp [E]; ring
      _ = 1 := ee
  · intro x y
    have hu : u=p*A+k*v := by linarith
    have hw : w=p*B+k*z := by linarith
    rw [hu,hw]; unfold Q
    linear_combination (v*x+z*y)^2*hk - (p*((m+2*p*k)*(A*x+B*y)*(v*x+z*y)+(k^2+r*n)*(v*x+z*y)^2))*ee
