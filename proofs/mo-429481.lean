import OMAStatements.S_mo_429481
import Mathlib
open OMA.S_mo_429481
private def frame (i : Fin 4) (p : V) : W :=
  let x := p 0; let y := p 1; let z := p 2
  let a := -(z^2+y^2); let b := x*y; let c := x*z; let d := -(x^2+z^2); let e := y*z
  ![![0,z,-y,-z,0,x], ![z,0,-x,0,z,-y], ![a,b,c,-b,-d,-e], ![b,d,e,a,b,c]] i

theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  refine ⟨frame, ?_, ?_⟩
  · intro i
    apply contDiff_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [frame] <;> fun_prop
  · intro p hp
    change p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 at hp
    constructor
    · intro i
      fin_cases i <;> constructor <;> simp [frame] <;> ring
    · apply Fintype.linearIndependent_iff.mpr
      intro g h i
      have H (j : Fin 6) := congrFun h j
      simp [Fin.sum_univ_succ, frame, Pi.smul_apply, smul_eq_mul] at H
      have H0 := H 0; have H1 := H 1; have H2 := H 2; have H3 := H 3; have H4 := H 4; have H5 := H 5
      simp at H0 H1 H2 H3 H4 H5
      let x := p 0; let y := p 1; let z := p 2
      let n := x^2+y^2+2*z^2
      have hn : n ≠ 0 := by dsimp [n,x,y,z]; nlinarith [sq_nonneg (p 2)]
      apply (mul_eq_zero.mp (_ : g i * n = 0)).resolve_right hn
      fin_cases i
      · dsimp [n,x,y,z]; linear_combination p 2*H1-p 1*H2-p 2*H3+p 0*H5
      · dsimp [n,x,y,z]; linear_combination p 2*H0-p 0*H2+p 2*H4-p 1*H5
      · dsimp [n,x,y,z]; linear_combination -(p 2^2+p 1^2)*H0+p 0*p 1*H1+p 0*p 2*H2-p 0*p 1*H3+(p 0^2+p 2^2)*H4-p 1*p 2*H5-g 2*(p 0^2+p 1^2+2*p 2^2)*hp
      · dsimp [n,x,y,z]; linear_combination p 0*p 1*H0-(p 0^2+p 2^2)*H1+p 1*p 2*H2-(p 2^2+p 1^2)*H3+p 0*p 1*H4+p 0*p 2*H5-g 3*(p 0^2+p 1^2+2*p 2^2)*hp
