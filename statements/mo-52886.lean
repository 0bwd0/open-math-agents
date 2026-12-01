import Mathlib

/-!
Source: https://mathoverflow.net/questions/52886

How many ordered self-avoiding square-lattice walks, with prescribed numbers of
nearest and next-nearest steps, are distinct up to symmetry? The question gives
the total oriented count as input and asks for the corresponding count of shapes.

A list of compass directions starts at the origin, thereby removing translation.
Even directions are axial and odd directions are diagonal. Self-avoidance says
that no nonempty consecutive block of steps has displacement zero. The square's
rotations and reflections act on the whole list, preserving the order of steps,
as in the nearest-neighbor sequence in the question. For positive length the
correction to the total is four for a single step type and zero for mixed types.
The empty walk gives one shape.

The question has no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_52886

abbrev Dir := ZMod 8

def step (d : Dir) : ℤ × ℤ :=
  ![(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)] d

def axial (d : Dir) : Bool := d.val % 2 == 0

def turn : DihedralGroup 4 → Dir → Dir
  | .r i, d => d + 2 * (i.val : Dir)
  | .sr i, d => -(d + 2 * (i.val : Dir))

def SelfAvoiding (w : List Dir) : Prop :=
  ∀ a b c : List Dir, w = a ++ b ++ c → b ≠ [] → (b.map step).sum ≠ 0

def Walk (m n : ℕ) :=
  {w : List Dir // w.length = m + n ∧ w.countP axial = m ∧ SelfAvoiding w}

def Shapes (m n : ℕ) :=
  Quot (fun u v : Walk m n => ∃ g : DihedralGroup 4, v.val.map (turn g) = u.val)

theorem main : ∀ m n : ℕ, Nat.card (Shapes m n) =
    if m + n = 0 then 1 else
      (Nat.card (Walk m n) + (if m = 0 ∨ n = 0 then 4 else 0)) / 8 := by
  sorry

end OMA.S_mo_52886
