import OMAStatements.S_mo_423839
import Mathlib
open OMA.S_mo_423839
private theorem basis0 (K L M : ℤ) : ∃ u v, oriented K L M u v := by
  let d : ℤ := Int.gcd K L
  obtain ⟨k,hk⟩ := Int.gcd_dvd_left K L
  obtain ⟨l,hl⟩ := Int.gcd_dvd_right K L
  change K = d*k at hk
  change L = d*l at hl
  by_cases hd : d = 0
  · have hK : K = 0 := by simpa [hd] using hk
    have hL : L = 0 := by simpa [hd] using hl
    refine ⟨![1,0,0], ![0,M,0], ?_⟩
    simp [oriented,hK,hL]
  · let a := Int.gcdA K L
    let b := Int.gcdB K L
    have H : d = K*a + L*b := Int.gcd_eq_gcd_ab K L
    rw [hk,hl] at H
    have H' : k*a+l*b = 1 := by rcases mul_eq_zero.mp (show d*(k*a+l*b-1)=0 by linarith only [H]) with e|e <;> first | contradiction | omega
    refine ⟨![-l,k,0], ![-a*M,-b*M,d], ?_⟩
    simp [oriented]
    constructor
    · linarith only [hk]
    constructor
    · linarith only [hl]
    · linear_combination M*H'

private theorem periods (K L M : ℤ) (h : Int.gcd (Int.gcd K L : ℤ) M = 1) (u v : Vec) (ho : oriented K L M u v) (x : Vec) : K*x 0+L*x 1+M*x 2=0 ↔ ∃ a b : ℤ, ∀ i, x i=a*u i+b*v i := by
  have H := Int.gcd_eq_gcd_ab (Int.gcd K L : ℤ) M
  rw [h,Int.gcd_eq_gcd_ab K L] at H
  obtain ⟨p,q,r,hb⟩ : ∃ p q r : ℤ, K*p+L*q+M*r=1 := by
    refine ⟨Int.gcdA K L * Int.gcdA (K * Int.gcdA K L + L * Int.gcdB K L) M, Int.gcdB K L * Int.gcdA (K * Int.gcdA K L + L * Int.gcdB K L) M, Int.gcdB (K * Int.gcdA K L + L * Int.gcdB K L) M, ?_⟩
    linear_combination -H
  clear H h
  obtain ⟨hK,hL,hM⟩ := ho
  subst K L M
  constructor
  · intro hx
    let a := x 0*(v 1*r-v 2*q)+x 1*(v 2*p-v 0*r)+x 2*(v 0*q-v 1*p)
    let b := x 0*(q*u 2-r*u 1)+x 1*(r*u 0-p*u 2)+x 2*(p*u 1-q*u 0)
    refine ⟨a,b,?_⟩
    intro i
    have hi : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
    rcases hi with rfl|rfl|rfl <;> dsimp only [a,b]
    · linear_combination p*hx-x 0*hb
    · linear_combination q*hx-x 1*hb
    · linear_combination r*hx-x 2*hb
  · rintro ⟨a,b,H⟩
    rw [H 0,H 1,H 2]; ring

theorem OMA.solution : type_of% @OMA.S_mo_423839.main := by
  intro K L M h
  refine ⟨basis0 K L M, ?_⟩
  intro u v ho
  refine ⟨periods K L M h u v ho, ?_⟩
  obtain ⟨hK,hL,hM⟩ := ho
  have hn : 0 < (K:ℝ)^2+(L:ℝ)^2+(M:ℝ)^2 := by
    by_contra! H
    have h₁ : (K:ℝ)=0 := by nlinarith [sq_nonneg (L:ℝ),sq_nonneg (M:ℝ)]
    have h₂ : (L:ℝ)=0 := by nlinarith [sq_nonneg (K:ℝ),sq_nonneg (M:ℝ)]
    have h₃ : (M:ℝ)=0 := by nlinarith [sq_nonneg (K:ℝ),sq_nonneg (L:ℝ)]
    norm_cast at h₁ h₂ h₃
    simp [h₁,h₂,h₃] at h
  let A : ℝ := dot u u
  let B : ℝ := dot u v
  let C : ℝ := dot v v
  let D := (K:ℝ)^2+(L:ℝ)^2+(M:ℝ)^2
  have gram : A*C-B^2=D := by
    dsimp [A,B,C,D,dot]; rw [← hK,← hL,← hM]; push_cast; ring
  have hA0 : 0 ≤ A := by dsimp [A,dot]; push_cast; nlinarith [sq_nonneg (u 0:ℝ),sq_nonneg (u 1:ℝ),sq_nonneg (u 2:ℝ)]
  have hA : 0 < A := lt_of_le_of_ne hA0 (by intro he; rw [← he] at gram; change 0 < D at hn; nlinarith [sq_nonneg B])
  let z : UpperHalfPlane := ⟨⟨B/A,Real.sqrt D/A⟩,div_pos (Real.sqrt_pos.2 hn) hA⟩
  refine ⟨z,rfl,rfl,?_,ModularGroup.exists_smul_mem_fd z⟩
  intro s t
  have hf : metricSq u v s t = s^2*A+2*s*t*B+t^2*C := by dsimp [metricSq,A,B,C,dot]; push_cast; ring
  rw [hf,Complex.normSq_apply]
  simp [Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,z]
  change s^2*A+2*s*t*B+t^2*C=A*((s+t*(B/A))*(s+t*(B/A))+(t*(Real.sqrt D/A))*(t*(Real.sqrt D/A)))
  field_simp [ne_of_gt hA]
  linear_combination t^2*gram - t^2*(Real.sq_sqrt (le_of_lt hn))
