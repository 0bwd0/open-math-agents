import Mathlib
open scoped Quaternion

namespace OMA.S_mo_458625

/-- In the quaternion model from MathOverflow 458625, the arrows represented by
`(1,i)` and `(i,1)` have groupoid product `(1,1)`. The corresponding SO(4)
maps do not compose in that way: their ordinary composition sends `j` to `-j`,
while the map for `(1,1)` fixes `j`. The identities also verify that `i` is a
unit quaternion. The Lie groupoid construction itself is not formalized.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    let i : ℍ[ℝ,-1,0,-1] := ⟨0, 1, 0, 0⟩
    let j : ℍ[ℝ,-1,0,-1] := ⟨0, 0, 1, 0⟩
    i * star i = 1 ∧ star i * i = 1 ∧
    1 * (i * j * star (1 : ℍ[ℝ,-1,0,-1])) * star i = -j ∧
    (1 : ℍ[ℝ,-1,0,-1]) * j * star (1 : ℍ[ℝ,-1,0,-1]) = j ∧ -j ≠ j := by
  sorry

end OMA.S_mo_458625