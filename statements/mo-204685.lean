import Mathlib
/-!
# A tensor-valued cup square need not be a coboundary
In the question take G = ℤ², the trivial two-dimensional representation over
ℚ, and the cocycle u(a,b) = diag(a,b). Identifying the tensor product of two
matrix spaces with its four-index array of coefficients, even twice the cup
square is not a coboundary: a coboundary on an abelian group with trivial
action is symmetric, while this cup square is not.
Source: https://mathoverflow.net/questions/204685
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_204685
abbrev G := ℤ × ℤ
abbrev M := Matrix (Fin 2) (Fin 2) ℚ
abbrev Tensor := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℚ

def cocycle (g : G) : M := !![(g.1 : ℚ), 0; 0, (g.2 : ℚ)]

def cup (g h : G) : Tensor := fun i j k l =>
  2 * cocycle g i j * cocycle h k l

theorem main :
    (∀ g h : G, cocycle (g+h) = cocycle g + cocycle h) ∧
    ¬ ∃ f : G → Tensor, ∀ g h : G, cup g h =
      fun i j k l => f h i j k l - f (g+h) i j k l + f g i j k l := by sorry
end OMA.S_mo_204685