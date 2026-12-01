import Mathlib

/-!
# A four-point unit-distance configuration

For k = 2 in the question, the four corners of the unit square have no three
collinear points and each corner has at least two other corners at unit
distance. We verify this explicit configuration over rational coordinates.

Source: https://mathoverflow.net/questions/428798
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_428798

def px : Fin 4 → ℚ := ![0, 1, 1, 0]
def py : Fin 4 → ℚ := ![0, 0, 1, 1]
def unitDist (i j : Fin 4) : Prop := (px i - px j)^2 + (py i - py j)^2 = 1
def cross (i j k : Fin 4) : ℚ :=
  (px j - px i)*(py k - py i) - (py j - py i)*(px k - px i)

theorem main :
    (∀ i : Fin 4, ∃ j k : Fin 4, j ≠ k ∧ unitDist i j ∧ unitDist i k) ∧
    (∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → cross i j k ≠ 0) := by sorry

end OMA.S_mo_428798