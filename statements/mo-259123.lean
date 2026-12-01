import Mathlib

/-!
Source: https://mathoverflow.net/questions/259123

Give concrete cocycle maps in Shapiro's isomorphism in every degree.
Use homogeneous bar coordinates: an n-cochain takes n+1 group elements.
It is stored on lists, with value zero at other lengths and at the empty
list. The coboundary is the alternating sum over omitted entries.
For inhomogeneous arguments g₁,...,gₙ, evaluate the homogeneous cochain
at the successive products 1,g₁,g₁g₂,...,g₁⋯gₙ.

Evaluation at the identity identifies homogeneous cochains of G with
coinduced coefficients with H-equivariant functions f on tuples from G.
The recovered coefficient at x is f applied after multiplying every entry
on the left by x. The theorem checks this identification with Mathlib's
coinduced module. Restrict f to tuples from H in one direction.
For the inverse, choose a left H-equivariant retraction r from G to H and
apply r to every entry. On cocycles one composite is the identity and the
other differs from the identity by the coboundary of an equivariant
cochain. Both formulas commute with the coboundary in all degrees.
A MathOverflow comment gave restriction and evaluation in general degree,
and the posted answer cited a low-degree inverse.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_259123

variable {X Y M : Type*}

def differential [AddCommGroup M] : List X → (List X → M) → M
  | [], _ => 0
  | x::xs, c => c xs - differential xs (fun l => c (x::l))

def pull (f : X → Y) (c : List Y → M) (l : List X) := c (l.map f)

def graded [Zero M] (d : ℕ) (c : List X → M) : Prop :=
  c [] = 0 ∧ ∀ l, l.length ≠ d → c l = 0

def homogeneous {H K : Type*} [Group H] [Group K] (A : Rep ℤ H) (i : H →* K)
    (c : List K → A) : Prop :=
  ∀ h l, c (l.map (fun x => i h * x)) = A.ρ h (c l)

def cocycle {H K : Type*} [Group H] [Group K] (A : Rep ℤ H) (i : H →* K)
    (n : ℕ) (c : List K → A) : Prop :=
  graded (n+1) c ∧ homogeneous A i c ∧ ∀ l, differential l c = 0

def coefficient {G : Type*} [Group G] (c : List G → M) (l : List G) (x : G) : M :=
  c (l.map (fun y => x*y))

theorem main : ∀ (G : Type*) [Group G] (H : Subgroup G) (A : Rep ℤ H),
    (∀ c : List G → A, homogeneous A H.subtype c → ∀ l,
      ∃ m : Rep.coind H.subtype A, m.val = coefficient c l) ∧
    (∀ F : List G → Rep.coind H.subtype A,
      (∀ g l, F (l.map (fun t => g*t)) = (Rep.coind H.subtype A).ρ g (F l)) →
      ∀ l x, coefficient (fun z => (F z).val 1) l x = (F l).val x) ∧
    ∃ r : G → H, (∀ h : H, r h.val = h) ∧
      (∀ (h : H) x, r (h.val*x) = h*r x) ∧
      (∀ (c : List G → A) l, differential l (pull H.subtype c) =
        differential (l.map H.subtype) c) ∧
      (∀ (c : List H → A) l, differential l (pull r c) = differential (l.map r) c) ∧
      ∀ n : ℕ,
        (∀ c : List H → A, cocycle A (MonoidHom.id H) n c →
          cocycle A H.subtype n (pull r c) ∧ pull H.subtype (pull r c) = c) ∧
        (∀ c : List G → A, cocycle A H.subtype n c →
          cocycle A (MonoidHom.id H) n (pull H.subtype c) ∧
          ∃ b : List G → A, graded n b ∧ homogeneous A H.subtype b ∧
            ∀ l, c l - pull r (pull H.subtype c) l = differential l b) := by
  sorry

end OMA.S_mo_259123

