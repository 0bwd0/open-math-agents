import Mathlib

/-!
Source: https://mathoverflow.net/questions/314154

The question gives two perspective triangles and asks for the barycentric
coordinates of their perspector. Write a,b,c for the interior angles of ABC,
place A at the origin and AB on the positive horizontal axis, and scale the
circumdiameter to one. The opposite side lengths are then sin a, sin b, sin c.
The five specified angles are encoded by the headings of DE, EF, FG, GH, HI.
A signed line parameter allows both orientations of each heading.

The function areas gives homogeneous barycentric coordinates of a point by
multiplying its signed distances to BC, CA, AB by the opposite side lengths.
A line from vertex i through a distinct point fixes the ratio of the other
two coordinates. The predicate sight expresses this for two indices. We
identify every normalized triple on all three sight lines, using the
perspectivity given in item 2. The formula depends only on ABC and not on D.
Already answered at the source: the asker posted an answer saying the result
was found earlier by Floor van Lamoen, in the paper Equilateral Chordal
Triangles, which gives the trilinear coordinates of this perspector; the
barycentric coordinates follow by multiplying by the side lengths. This pair
checks that known formula.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_314154

open Real

abbrev Pt := ℝ × ℝ
abbrev Triple := Fin 3 → ℝ

def segment (u v p : Pt) : Prop :=
  ∃ t : ℝ, t ∈ Set.Icc 0 1 ∧ p.1 = (1-t)*u.1 + t*v.1 ∧ p.2 = (1-t)*u.2 + t*v.2

def heading (θ : ℝ) (p q : Pt) : Prop :=
  ∃ t : ℝ, q.1 = p.1 + t*cos θ ∧ q.2 = p.2 + t*sin θ

noncomputable def height (θ : ℝ) (o p : Pt) : ℝ :=
  (p.2-o.2)*cos θ - (p.1-o.1)*sin θ

noncomputable def areas (a b c : ℝ) (p : Pt) : Triple :=
  ![sin a * height (π-b) (sin c,0) p,
    sin b * height (π+a) (0,0) p, sin c * height 0 (0,0) p]

def sight (i j : Fin 3) (q p : Triple) : Prop :=
  (q i ≠ 0 ∨ q j ≠ 0) ∧ q i * p j = q j * p i

noncomputable def weight (a b c : ℝ) : ℝ :=
  sin a / (sin ((2*b+c)/3) * sin ((b+2*c)/3))

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a+b+c = π →
    ∀ D E F G H I A₁ B₁ C₁ : Pt,
    let A : Pt := (0,0)
    let B : Pt := (sin c,0)
    let C : Pt := (sin b*cos a,sin b*sin a)
    segment A B D → segment C A E → segment B C F →
    segment A B G → segment C A H → segment B C I →
    heading (π-(2*b+c)/3) D E → heading (a-(a+2*b)/3) E F →
    heading (π-b-(a+2*c)/3) F G → heading (π-(b+2*c)/3) G H →
    heading (a-(2*a+b)/3) H I →
    heading (π-b-(a+2*c)/3) G A₁ → heading (a-(2*a+b)/3) H A₁ →
    heading (π-(2*b+c)/3) D B₁ → heading (a-(2*a+b)/3) H B₁ →
    heading (π-(2*b+c)/3) E C₁ → heading (π-b-(a+2*c)/3) F C₁ →
    ∀ p : Triple, p 0 + p 1 + p 2 = 1 →
    sight 1 2 (areas a b c A₁) p → sight 2 0 (areas a b c B₁) p →
    sight 0 1 (areas a b c C₁) p →
    let w : Triple := ![weight a b c,weight b c a,weight c a b]
    ∀ i, p i = w i / (w 0 + w 1 + w 2) := by
  sorry

end OMA.S_mo_314154

