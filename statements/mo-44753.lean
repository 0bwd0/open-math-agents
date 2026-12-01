import Mathlib
/-! # Is evaluating limits with dual numbers sound?
https://mathoverflow.net/questions/44753 -/
namespace OMA.S_mo_44753
open Filter
open scoped Topology
inductive Expr where
  | var
  | lit (c : ℂ)
  | add (a b : Expr)
  | neg (a : Expr)
  | mul (a b : Expr)
  | quot (a b : Expr)
  | exp (a : Expr)
  | log (a : Expr)

noncomputable def val : Expr → ℂ → ℂ
  | .var => id
  | .lit c => fun _ => c
  | .add a b => val a + val b
  | .neg a => -val a
  | .mul a b => val a * val b
  | .quot a b => val a / val b
  | .exp a => fun z => Complex.exp (val a z)
  | .log a => fun z => Complex.log (val a z)

def Defined : Expr → ℂ → Prop
  | .var, _ | .lit _, _ => True
  | .add a b, z | .mul a b, z => Defined a z ∧ Defined b z
  | .neg a, z | .exp a, z => Defined a z
  | .log a, z => Defined a z ∧ val a z ∈ Complex.slitPlane
  | .quot a b, z => Defined a z ∧ Defined b z ∧ val b z ≠ 0

/-- `Eval p e x u` computes the coefficient pair x + u ε. The permission p
is switched off inside both operands of a nilpotent-by-nilpotent quotient. -/
inductive Eval : Bool → Expr → ℂ → ℂ → Prop where
  | var {p : Bool} : Eval p .var 0 1
  | lit {p : Bool} {c : ℂ} : Eval p (.lit c) c 0
  | add {p : Bool} {a b : Expr} {x u y v : ℂ} :
      Eval p a x u → Eval p b y v → Eval p (.add a b) (x+y) (u+v)
  | neg {p : Bool} {a : Expr} {x u : ℂ} :
      Eval p a x u → Eval p (.neg a) (-x) (-u)
  | mul {p : Bool} {a b : Expr} {x u y v : ℂ} :
      Eval p a x u → Eval p b y v → Eval p (.mul a b) (x*y) (u*y+x*v)
  | quot {p : Bool} {a b : Expr} {x u y v : ℂ} :
      Eval p a x u → Eval p b y v → y ≠ 0 →
      Eval p (.quot a b) (x/y) ((u*y-x*v)/y^2)
  | exp {p : Bool} {a : Expr} {x u : ℂ} :
      Eval p a x u → Eval p (.exp a) (Complex.exp x) (Complex.exp x * u)
  | log {p : Bool} {a : Expr} {x u : ℂ} :
      Eval p a x u → x ∈ Complex.slitPlane →
      Eval p (.log a) (Complex.log x) (u/x)
  | cancel {a b : Expr} {u v : ℂ} :
      Eval false a 0 u → Eval false b 0 v → v ≠ 0 →
      Eval true (.quot a b) (u/v) 0

theorem main : ∀ (e : Expr) (x u : ℂ), Eval true e x u →
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), Defined e z) ∧ Tendsto (val e) (𝓝[≠] 0) (𝓝 x) := by sorry
end OMA.S_mo_44753
