import Mathlib

/-!
# Dimension of the image of the Young symmetrizer `c_{(2,1)}` in `⊗³ V`

Source: https://mathoverflow.net/questions/252331

The post considers the Young symmetrizer `c_{(2,1)} = () + (12) - (13) - (132)` of the tableau
`1 2 / 3`.  Its image in `⊗³ V` is spanned by the tensors
`v₁ ⊗ v₂ ⊗ v₃ + v₂ ⊗ v₁ ⊗ v₃ - v₃ ⊗ v₂ ⊗ v₁ - v₃ ⊗ v₁ ⊗ v₂`,
and it is the Schur module `S_{(2,1)} V`.

**What is formalized (Question 1 of the post).**  "The dimension of `S_{(2,1)} V` shall be
`(n+1) n (n-1) / 3`, where `n = dim V`", i.e. the expression above "has dimension
`(n+1) n (n-1) / 3` in `⊗³ V`".  The precise mathematical claim is: for every finite-dimensional
vector space `V` of dimension `n`, the subspace of `⊗³ V` spanned by all the tensors
`v₁ ⊗ v₂ ⊗ v₃ + v₂ ⊗ v₁ ⊗ v₃ - v₃ ⊗ v₂ ⊗ v₁ - v₃ ⊗ v₁ ⊗ v₂` (`v₁ v₂ v₃` ranging over `V`)
has dimension `(n+1) n (n-1) / 3`.
The remark "without using `dim S_{(2,1)} = dim (Λ²V ⊗ V) - dim Λ³V`" asks for a way to see the
claim directly; this is a request about the method and not part of the claim, so any proof
settles the claim.  Question 2 ("is the above true for other partitions `λ`?") is open ended and
states no precise claim; it is not formalized.

**Conventions.**
* `V` is a finite-dimensional vector space over a field `K`, `n = Module.finrank K V`.  No
  hypothesis on `K` is imposed: the source follows Fulton and Harris (`K = ℂ`), and the claim is
  stated for every field, in particular for `ℂ` (it is true in every characteristic).
* `⊗³ V` is Mathlib's third tensor power `⨂[K]^3 V` and `v₁ ⊗ v₂ ⊗ v₃` is
  `PiTensorProduct.tprod K ![v₁, v₂, v₃]`.
* The four summands are the images of `()`, `(12)`, `(13)`, `(132)` under the convention of the
  post, in which a permutation `σ` sends `v₁ ⊗ v₂ ⊗ v₃` to `v_{σ 1} ⊗ v_{σ 2} ⊗ v_{σ 3}`;
  `youngTensor K v₁ v₂ v₃` is exactly the displayed expression of the post.
* `youngSpace K V` is the linear span of all `youngTensor K v₁ v₂ v₃` with `v₁ v₂ v₃ ∈ V`; it is
  the image of the linear operator `c_{(2,1)}` on `⊗³ V`, since pure tensors span `⊗³ V`.
* The claim is an equation in `ℚ`, so there is no truncated subtraction or division in `ℕ`:
  `(finrank (youngSpace K V) : ℚ) = (n + 1) * n * (n - 1) / 3`  (both sides are `0` for `n ≤ 1`).
-/

open scoped TensorProduct

namespace OMA.S_mo_252331

/-- `v₁ ⊗ v₂ ⊗ v₃ + v₂ ⊗ v₁ ⊗ v₃ - v₃ ⊗ v₂ ⊗ v₁ - v₃ ⊗ v₁ ⊗ v₂ ∈ ⊗³ V`, the image of
`v₁ ⊗ v₂ ⊗ v₃` under `c_{(2,1)} = () + (12) - (13) - (132)`, as displayed in the post. -/
noncomputable def youngTensor (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v₁ v₂ v₃ : V) : ⨂[K]^3 V :=
  PiTensorProduct.tprod K ![v₁, v₂, v₃] + PiTensorProduct.tprod K ![v₂, v₁, v₃]
    - PiTensorProduct.tprod K ![v₃, v₂, v₁] - PiTensorProduct.tprod K ![v₃, v₁, v₂]

/-- The subspace of `⊗³ V` spanned by all the tensors `youngTensor K v₁ v₂ v₃`
(the image of the Young symmetrizer `c_{(2,1)}`, i.e. the Schur module `S_{(2,1)} V`). -/
def youngSpace (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (⨂[K]^3 V) :=
  Submodule.span K {w | ∃ v₁ v₂ v₃ : V, w = youngTensor K v₁ v₂ v₃}

theorem main : ∀ (K : Type*) [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V],
    (Module.finrank K (youngSpace K V) : ℚ) =
      ((Module.finrank K V : ℚ) + 1) * (Module.finrank K V : ℚ) *
        ((Module.finrank K V : ℚ) - 1) / 3 := by
  sorry

end OMA.S_mo_252331
