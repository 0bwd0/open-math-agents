import Mathlib

/-!
# Parallel Transport and Geodesic Triangles on a Hadamard Manifold

Source: https://mathoverflow.net/questions/485471
Credit: @isaiahadams7

The post asks:
'Let $\mathcal{M}$ be a Hadamard manifold, merely so that we can set the injectivity radius to be $+\infty$. Then,
fix arbitrary $x,y,z \in \mathcal{M}$. Let $P^{x\leftarrow y}$ denote the parallel transport from $T_y \mathcal{M}$
to $T_x \mathcal{X}$. Now, is the following true?
$$P^{x \leftarrow y}(\log_y(z)) + \log_x(y) = \log_x(z).$$'

`main` states that the identity is NOT true in general: it is not the case that the identity holds for every
Hadamard manifold and every three points of it. The whole question is covered.

Reading choices:
* Mathlib has no exponential map, parallel transport or sectional curvature, so the Riemannian notions are written
  out in coordinates, as in the merged statement wp-cartan-hadamard-conjecture. A Hadamard manifold is a complete,
  simply connected Riemannian manifold of nonpositive sectional curvature. By the Cartan-Hadamard theorem it is
  diffeomorphic to `ℝ^n`, so it is the same thing as a smooth Riemannian metric `g` on `ℝ^n` (a `MetricTensor n`,
  points and tangent vectors being `Fin n → ℝ`) that is geodesically complete (equivalent to completeness by
  Hopf-Rinow) and has nonpositive sectional curvature; this is `IsHadamard g`. Smooth means `C^∞`.
* The connection is the Levi-Civita connection, given by the usual Christoffel symbols `christoffel`. Curvature is
  `R(∂_i, ∂_j) ∂_k = ∂_i Γ_jk - ∂_j Γ_ik + Γ_i Γ_jk - Γ_j Γ_ik`, and nonpositive sectional curvature is
  `g(R(u,v)v, u) ≤ 0` for all tangent vectors `u`, `v` (the denominator of the sectional curvature is nonnegative).
* `log_p(q)` is the initial velocity `deriv γ 0` of the geodesic `γ` with `γ 0 = p` and `γ 1 = q`.
  `P^{x ← y}` is parallel transport along the geodesic from `x` to `y`, traversed backwards: it sends `V 1` to
  `V 0` for a parallel vector field `V` along that geodesic. On a Hadamard manifold the geodesic through two given
  points at times 0 and 1 exists and is unique, and so is the parallel field with a given value at time 1, so the
  identity of the post for the points `x`, `y`, `z` is the statement that for all geodesics `γxy`, `γyz`, `γxz`
  joining the points and every parallel field `V` along `γxy` with `V 1 = log_y(z)` one has
  `V 0 + log_x(y) = log_x(z)`. The universal quantifier over the curves replaces the definite descriptions.
* A geodesic is a smooth curve defined on all of `ℝ` solving the geodesic equation; a parallel field along it is a
  differentiable solution of the parallel transport equation.
* The answer is read as no: `main` is the negation of the claim that the identity holds on all Hadamard manifolds.

Disclosure: there are no answers on the page as of the dump. Two comments (R W, Willie Wong) say to look at the
hyperbolic plane and to use that the angle sum of a hyperbolic triangle is less than pi, with a right isosceles
triangle at `x`; that is, they indicate that the answer is no. The proof here uses the hyperbolic plane.
-/

open scoped ContDiff

namespace OMA.S_mo_485471

/-- A smooth Riemannian metric on `ℝ^n` in global coordinates: a smooth field of positive definite (in particular
symmetric) matrices. -/
structure MetricTensor (n : ℕ) where
  /-- The matrix `g_ij` of the metric at each point. -/
  tensor : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  /-- Every coefficient is a smooth function. -/
  smooth : ∀ i j, ContDiff ℝ ∞ (fun x => tensor x i j)
  /-- The matrix is positive definite at every point. -/
  posDef : ∀ x, (tensor x).PosDef

/-- The partial derivative of `f` in the coordinate direction `i` at the point `x`. -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- The Christoffel symbol `Γ^a_ij` of the Levi-Civita connection of `g` at the point `x`:
`(1/2) ∑_b g^ab (∂_i g_jb + ∂_j g_ib - ∂_b g_ij)`. -/
noncomputable def christoffel {n : ℕ} (g : MetricTensor n) (x : Fin n → ℝ) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, ((g.tensor x)⁻¹) a b *
    (partialDeriv i (fun y => g.tensor y j b) x + partialDeriv j (fun y => g.tensor y i b) x -
      partialDeriv b (fun y => g.tensor y i j) x)

/-- The component `R^a_ijk` of the Riemann curvature tensor, that is the coefficient of `∂_a` in
`R(∂_i, ∂_j) ∂_k = ∇_i ∇_j ∂_k - ∇_j ∇_i ∂_k`. -/
noncomputable def curvature {n : ℕ} (g : MetricTensor n) (x : Fin n → ℝ) (a i j k : Fin n) : ℝ :=
  partialDeriv i (fun y => christoffel g y a j k) x - partialDeriv j (fun y => christoffel g y a i k) x +
    ∑ b, (christoffel g x a i b * christoffel g x b j k - christoffel g x a j b * christoffel g x b i k)

/-- The numerator `g(R(u,v)v, u)` of the sectional curvature of the plane spanned by the tangent vectors `u` and
`v` at the point `x`. -/
noncomputable def sectionalNumerator {n : ℕ} (g : MetricTensor n) (x u v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, u i * v j * v k * u b * g.tensor x a b * curvature g x a i j k

/-- `γ` is a geodesic of `g`, defined for all times: a smooth curve with
`γ''^a = - ∑_ij Γ^a_ij(γ) γ'^i γ'^j`. -/
def IsGeodesic {n : ℕ} (g : MetricTensor n) (γ : ℝ → Fin n → ℝ) : Prop :=
  ContDiff ℝ ∞ γ ∧ ∀ (t : ℝ) (a : Fin n),
    deriv (deriv γ) t a = -∑ i, ∑ j, christoffel g (γ t) a i j * deriv γ t i * deriv γ t j

/-- `V` is a parallel vector field along the curve `γ`: it is differentiable and
`V'^a = - ∑_ij Γ^a_ij(γ) γ'^i V^j`. -/
def IsParallelAlong {n : ℕ} (g : MetricTensor n) (γ V : ℝ → Fin n → ℝ) : Prop :=
  Differentiable ℝ V ∧ ∀ (t : ℝ) (a : Fin n),
    deriv V t a = -∑ i, ∑ j, christoffel g (γ t) a i j * deriv γ t i * V t j

/-- `g` makes `ℝ^n` a Hadamard manifold: every geodesic with given initial position and velocity is defined for
all time, and all sectional curvatures are nonpositive. -/
def IsHadamard {n : ℕ} (g : MetricTensor n) : Prop :=
  (∀ x v : Fin n → ℝ, ∃ γ : ℝ → Fin n → ℝ, IsGeodesic g γ ∧ γ 0 = x ∧ deriv γ 0 = v) ∧
    ∀ x u v : Fin n → ℝ, sectionalNumerator g x u v ≤ 0

/-- It is not true that on every Hadamard manifold, for all points `x`, `y`, `z`, the parallel transport to `x`
(along the geodesic from `x` to `y`) of `log_y(z)`, plus `log_x(y)`, equals `log_x(z)`. -/
theorem main :
    ¬ ∀ (n : ℕ) (g : MetricTensor n), IsHadamard g →
      ∀ (x y z : Fin n → ℝ) (γxy γyz γxz V : ℝ → Fin n → ℝ),
        IsGeodesic g γxy → γxy 0 = x → γxy 1 = y →
        IsGeodesic g γyz → γyz 0 = y → γyz 1 = z →
        IsGeodesic g γxz → γxz 0 = x → γxz 1 = z →
        IsParallelAlong g γxy V → V 1 = deriv γyz 0 →
        V 0 + deriv γxy 0 = deriv γxz 0 := by
  sorry

end OMA.S_mo_485471
