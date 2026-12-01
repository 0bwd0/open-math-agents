import OMAStatements.S_mo_237097
import Mathlib
open OMA.S_mo_237097 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_237097.main := by
  intro K _ _ p q irr v hv hx hy hz
  obtain ⟨hp,hq⟩ := hv
  simp [hx, hy, Conic.val, hz] at hp hq
  let L (s : Conic K) : MvPolynomial (Fin 4) K := C s.a * X 0 + C s.b * X 1 + C s.d * X 2
  let M (s : Conic K) : MvPolynomial (Fin 4) K := C s.c * X 1 + C s.e * X 2
  let D := (X 3 - L p)*(X 3 - M q) - M p * L q
  have hd : ¬ Vanishes p q D := by
    intro h
    have hh := h ![0,0,0,1] (by simp [Cone, Conic.val])
    simpa [D,L,M] using hh
  have prod0 : Vanishes p q (D * X 0) ∧ Vanishes p q (D * X 1) := by
    constructor <;> intro w hw <;> obtain ⟨h1,h2⟩ := hw <;>
      simp [Conic.val,hp,hq] at h1 h2 <;> simp only [D,L,M,map_mul,map_sub,map_add,eval_X,eval_C]
    · linear_combination (w 3 - (q.c*w 1 + q.e*w 2))*h1 + (p.c*w 1+p.e*w 2)*h2
    · linear_combination (q.a*w 0+q.b*w 1+q.d*w 2)*h1 + (w 3-(p.a*w 0+p.b*w 1+p.d*w 2))*h2
  have xx := (irr _ _ prod0.1).resolve_left hd
  have yy := (irr _ _ prod0.2).resolve_left hd
  by_cases h : p.c = 0
  · have hh := yy ![0,1,0,q.c] (by simp [Cone,Conic.val,h])
    simpa using hh
  · let T : Polynomial K := Polynomial.C p.c * Polynomial.X^3 + Polynomial.C (p.b-q.c) * Polynomial.X^2 + Polynomial.C (p.a-q.b)*Polynomial.X - Polynomial.C q.a
    have deg : T.degree = 3 := by
      dsimp [T]
      compute_degree! <;> simpa using h
    obtain ⟨r,hr⟩ := IsAlgClosed.exists_root T (by rw [deg]; decide)
    change T.eval r = 0 at hr
    simp [T] at hr
    have hh := xx ![1,r,0,p.val 1 r 0] (by
      simp [Cone,Conic.val]
      linear_combination hr)
    simpa using hh
