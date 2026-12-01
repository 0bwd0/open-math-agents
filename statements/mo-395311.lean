import Mathlib

/-!
# Are the annulus algebras `A_r` and `A_R` isomorphic as algebras?

Source: https://mathoverflow.net/questions/395311

The question: let `1 < r < R`, let `U_r = {z ∈ ℂ | 1 < |z| < r}` and `U_R = {z ∈ ℂ | 1 < |z| < R}`
(two annuli that are not biholomorphic), and let `A_r` (resp. `A_R`) be the Banach algebra of all
functions from the closed annulus `closure U_r` (resp. `closure U_R`) to `ℂ` that are continuous
and holomorphic in the interior of the closed annulus.  *Are these two complex Banach algebras
isomorphic algebras?*

Part formalized: the main yes/no question, as the affirmative claim, for every pair `1 < r < R`
(the final note of the post, a literature request, is not a mathematical claim).

Conventions and reading choices.
* `U r` is the open annulus `{z | 1 < ‖z‖ ∧ ‖z‖ < r}`; the closed annular region is `closure (U r)`
  (for `1 < r` this is `{z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r}`), and its interior is `U r` itself.
* `A r` is the subalgebra of `C(closure (U r), ℂ)` (continuous complex functions on the compact
  closed annulus, pointwise operations, the sup norm makes it a Banach algebra) of those `f`
  that are holomorphic on `U r`.  Since `f` lives on a subtype, holomorphy is expressed by:
  some `F : ℂ → ℂ` agrees with `f` on `closure (U r)` and is complex differentiable on the open
  set `U r` (the values of `F` outside the closed annulus are irrelevant).
* `isomorphic algebras` is read in the weakest (purely algebraic) sense: there is a `ℂ`-algebra
  isomorphism `A r ≃ₐ[ℂ] A R`, no continuity or isometry is required.  (An isomorphism of Banach
  algebras in any stronger sense is in particular one of these.)
* `r` and `R` are real numbers with `1 < r < R`, universally quantified as in the question.
-/

namespace OMA.S_mo_395311

/-- The open annulus `U_r = {z ∈ ℂ | 1 < |z| < r}`. -/
def U (r : ℝ) : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < r}

/-- The algebra `A_r` of continuous functions on the closed annulus `closure (U r)` that are
holomorphic on the open annulus `U r`, as a subalgebra of `C(closure (U r), ℂ)`. -/
def A (r : ℝ) : Subalgebra ℂ C(closure (U r), ℂ) where
  carrier := {f | ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (U r) ∧ ∀ x : closure (U r), F x = f x}
  mul_mem' := by
    rintro f g ⟨F, hF, hFf⟩ ⟨G, hG, hGg⟩
    exact ⟨fun z => F z * G z, hF.mul hG, fun x => by simp [hFf x, hGg x]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hFf⟩ ⟨G, hG, hGg⟩
    exact ⟨fun z => F z + G z, hF.add hG, fun x => by simp [hFf x, hGg x]⟩
  algebraMap_mem' := fun c =>
    ⟨fun _ => c, differentiableOn_const c, fun x => by simp [Algebra.algebraMap_eq_smul_one]⟩

theorem main : ∀ r R : ℝ, 1 < r → r < R → Nonempty (A r ≃ₐ[ℂ] A R) := by sorry

end OMA.S_mo_395311
